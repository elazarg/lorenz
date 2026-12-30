"""Compare the exported owner procedure, a reservation model and one Wasm image."""
import argparse
import itertools
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "tests"))

import source
from plugin_meter import MASK, Module
from plugins import NODE, WABT, engine, expect, invoke, report

PROC = ROOT / "examples/owners/frame.lorlib"
TARGET = ROOT / "examples/owners/frame-target.lor"
SAMPLE = [42, 0, 7]


def plan(xs, cells):
    """Path, planned width, returned owner, call draw/debit/peak, refusals and next cell cut."""
    # First stage a dense owner. The wire descriptor and the saved count
    # must both fit, even if planning never proceeds to a reservation.
    n = len(xs)
    wire = [y for x in xs for y in ([x] if x else [0, 0])] + [0, 1]
    m, z = len(wire), xs.count(0)
    free = cells - (n + 1)
    if m > 4096:
        steps = 26 + 16*n + 4*z
        return 0, m, xs, steps, steps, 2, 0, "-"
    steps = 31 + 17*n + 5*z
    if free < m + 1:
        return 1, m, xs, steps, steps - m + 1, 2, 2, str(n + 2 + m)
    if free == m + 1:
        steps += 11 + 8*n + 2*z
        return 2, m, wire, steps, steps, m + 1, 1, str(cells + 1)
    return 3, m, wire, steps, steps, m + 2, 0, "-"


def requests():
    # A larger space grant can admit a retry that needs a larger step grant.
    for fuel, cells in [(93, 10), (93, 11), (93, 12), (129, 11), (130, 11), (88, 10)]:
        yield SAMPLE, fuel, cells, 2
    yield SAMPLE, 93, 12, 0
    for n in range(4):
        for xs in itertools.product((0, MASK), repeat=n):
            xs = list(xs)
            cut = 2*n + xs.count(0) + 4
            for cells in (n, n+1, n+2, cut-1, cut, cut+1):
                draw = n + 3 + plan(xs, cells)[3]
                yield xs, draw, cells, 2
                if cells >= n+3:
                    yield xs, draw-1, cells, 2
                    yield xs, draw, cells, 1
            yield xs, n+2, cut+1, 2
    # Both sides of the planned-width limit with different zero counts.
    for xs, cells in [([0]*2047, 2047+2+4096), ([0]*2047+[1], 2048+3),
                      ([MASK]*4094, 4094+3+4096), ([1]*4095, MASK), ([0]*4096, MASK)]:
        draw = len(xs) + 3 + plan(xs, cells)[3]
        yield xs, draw, cells, 2
        if len(xs) <= 2048:
            yield xs, draw-1, cells, 2
    yield [1]*4097, MASK, MASK, 2
    yield SAMPLE, MASK, MASK, MASK
    yield [], 34, 5, 2


def csv(xs):
    return ",".join(map(str, xs)) or "-"


def driver(cases):
    lines = [f"frame {csv(xs)} {fuel} {cells} {depth}" for xs, fuel, cells, depth in cases]
    run = subprocess.run(["lake", "env", "lean", "--run", HERE / "Run.lean", PROC],
                         cwd=ROOT, env=dict(os.environ, LEAN_NUM_THREADS="1"),
                         input="\n".join(lines)+"\n", text=True, stdout=subprocess.PIPE,
                         check=True, timeout=90)
    return run.stdout.splitlines()


def receipt(case, line):
    xs, fuel, cells, depth = case
    n = len(xs)
    if line.startswith("inconclusive:"):
        raise RuntimeError(f"owner checker exhausted at length {n}, no verdict: {line}")
    if n > 4096:
        assert line.startswith("invalid CSV exceeds 4096 words"), line
        return None
    stage = (n+3, n+1, 0)
    if fuel < stage[0] or cells < stage[1]:
        assert line.startswith("denied staging "), line
        return None
    path, m, data, draw, debit, peak, refused, cut = plan(xs, cells)
    total = (draw+stage[0], peak+stage[1], 2)
    if fuel < total[0] or cells < total[1] or depth < 2:
        assert line.startswith("denied call "), line
        return None
    tag, *parts = line.split()
    fields = dict(part.split("=") for part in parts)
    assert tag == ("left" if path >= 2 else "right"), line
    assert json.loads(fields["data"]) == data
    cap = len(data)
    expected = dict(cap=cap, stage=csv(stage), call=csv((draw, peak, 2)), total=csv(total),
                    work=debit+stage[0], live=cap+1, refused=refused, next=cut)
    assert all(fields[k] == str(v) for k, v in expected.items()), (n, line, expected)
    charges = (map(int, fields[k].split(",")) for k in ("call", "linked", "public"))
    assert all(a <= b <= c for a, b, c in zip(*charges, strict=True)), line
    # Header words are path, planned width, step peak, net debit and cell peak.
    # A left moves the frame after the header. A right keeps the original owner.
    header = [path, m, total[0], int(fields["work"]), total[1]]
    return header + data if tag == "left" else header


def transport(n, audit):
    # The stream and its publication grant are independent of the three
    # words that specify the owner's resources.
    steps, cells = 12*n+126, 3*n+7
    yield [steps, cells, 1, 1], True, False
    if audit:
        for i in range(4):
            short = [steps, cells, 1, 1]
            short[i] -= 1
            yield short, True, i < 3
        yield [steps, cells, 1, 2], False, False


def replay(wasm, cases):
    text = invoke("compile", TARGET, wasm, "--pages", 1)
    assert text == invoke("certify", TARGET, wasm, "--pages", 1)
    for n in (0, 3, 4096):
        expect(f"steps<={12*n+126} cells<={3*n+7} frames<=1 Calls<=1",
               invoke("price", TARGET, n))
    meter = Module(wasm.read_bytes()) if WABT else None
    code = None
    tools = ROOT / "experiments/compiler/talos"
    if meter and shutil.which("wat2wasm") and shutil.which("wasm-interp"):
        sys.path.insert(0, str(tools))
        import wabt
        code = wabt.instrument(subprocess.check_output([WABT, "--no-debug-names", wasm], text=True))
    rows, replies = [], []
    paths = set()
    interpreted = 0
    for case, line in zip(cases, driver(cases), strict=True):
        xs, fuel, cells, depth = case
        n = len(xs)
        packet = receipt(case, line)
        if packet:
            paths.add(packet[0])
        audit = xs == SAMPLE and fuel in (93, 130) and depth == 2
        for grants, ack, short in transport(n, audit):
            calls = grants[3]
            args = grants + [fuel, cells, depth]
            denied = n > 4096 or short
            status = 0 if denied else 1 if packet is None else 2 if not calls else 4 if ack else 3
            sent = packet if status >= 3 else None
            spent = int(sent is not None)
            rows.append((xs, args, ack))
            replies.append(dict(status=status, sent=sent, spent=spent, remaining=calls-spent))
            if audit or n > 4096 or not NODE:
                trace = invoke("trace", TARGET, "--wasm", wasm, csv(xs), *args,
                               *([] if ack else ["--refuse"]))
                payload = "none" if sent is None else "[" + csv(sent) + "]"
                expect(f"status={status} sent={payload} spent={spent} remaining={calls-spent}", trace)
            if meter and (audit or n > 4096):
                raw = [n, *args]
                writes = []
                r = meter.run(xs, raw, ack, writes=writes, limit=report(text)["ops"])
                assert (r.status, r.sent) == (status, sent)
                stored = 0 if denied else len(packet or [])
                assert writes == [meter.scratch + 4*i for i in range(stored)]
                scans = 2 if packet and packet[0] >= 2 else 1
                assert r.loads == (0 if denied else scans*n)
                expect(f"ops={r.ops} stack={r.stack} control={r.control}", trace)
                if code:
                    observed = wabt.replay(code, [[] if denied else xs], raw, ack, meter)
                    assert observed.result == r
                    assert observed.reads == ([] if denied else [4*i for i in range(n)]*scans)
                    assert [a for a, _ in observed.writes] == writes
                    interpreted += 1
    assert paths == {0, 1, 2, 3}
    if NODE:
        assert engine(wasm, rows) == replies
    print(f"{len(cases)} driver inputs, {len(rows)} transport calls, {interpreted} wasm-interp "
          f"replays (Node={bool(NODE)}, WABT meter={bool(meter)})")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lorenz", type=Path, default=ROOT / ".lake/build/bin/lorenz")
    source.CLI = parser.parse_args().lorenz.resolve()
    with TemporaryDirectory() as folder:
        replay(Path(folder) / "frame.wasm", list(requests()))
