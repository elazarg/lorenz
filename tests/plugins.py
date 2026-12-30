"""Feed fresh runtime data to unchanged Lorenz binaries and compare independent engines."""
from itertools import product
import json
from pathlib import Path
import random
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

from plugin_meter import MASK, Module
from plugin_meter_test import check as check_meter
from source import ROOT, expect, invoke

NODE = shutil.which("node")
WABT = shutil.which("wasm2wat")
EX = ROOT / "examples/plugins"
ENTRY = EX / "receive.lor"
BASE = EX / "decode-frame.lorlib"
FAST = EX / "decode-frame-fast.lorlib"
SWAP = ("--replace", BASE, FAST)
ENGINE = """
import {readFileSync} from 'node:fs';
import {load} from './tools/plugin.mjs';
const run = load(readFileSync(process.argv[1]));
const samples = JSON.parse(readFileSync(0, 'utf8'));
console.log(JSON.stringify(samples.map(([xs, args, ack]) => run(xs, args, () => ack))));
"""


def engine(file, rows):
    p = subprocess.run([NODE, "--input-type=module", "-e", ENGINE, str(file)], cwd=ROOT,
                       input=json.dumps(rows), text=True, capture_output=True, timeout=30)
    assert not p.returncode, p.stderr
    return json.loads(p.stdout)


def report(text):
    return {k: int(v) for k, v in re.findall(r"\b(ops|bytes|stack|control|locals|pages)=(\d+)", text)}


def wire(payload):
    return [x for w in payload for x in ([w] if w else [0, 0])] + [0, 1]


def samples():
    # These inputs are generated only after compiling both providers.
    alphabet = (0, 1, 2, MASK)
    valid = {tuple(wire(xs)): list(xs) for n in range(4) for xs in product(alphabet, repeat=n)}
    for n in range(6):
        for xs in product(alphabet, repeat=n):
            valid.setdefault(xs, None)
    rng = random.Random(0xCA11)
    for _ in range(64):
        payload = [rng.choice([0, 1, rng.getrandbits(32)]) for _ in range(rng.randrange(60))]
        ys = tuple(wire(payload))
        valid[ys] = payload
        valid[ys + (0,)] = None
    valid[tuple([MASK] * 4094 + [0, 1])] = [MASK] * 4094
    valid[tuple([0] * 4096)] = None
    valid[tuple([1] * 4097)] = None
    for xs, payload in valid.items():
        n = len(xs)
        allowed = n <= 4096
        yield (xs, [8*n + 11, 2*n, 1, 1], True), (4 if payload is not None else 1 if allowed else 0, payload)
    for xs, result in [([42, 0, 0, 7, 0, 1], [42, 0, 7]), ([0, 1], []), ([0, 1, 7], None)]:
        work, cells = 8*len(xs) + 11, 2*len(xs)
        for paid, room, frame, calls, ack in product(
                (work - 1, work, MASK), (cells - 1, cells, MASK), (0, 1), (0, 1, MASK), (False, True)):
            if paid < work or room < cells or frame < 1:
                status = 0
            elif result is None:
                status = 1
            elif not calls:
                status = 2
            else:
                status = 4 if ack else 3
            yield (xs, [paid, room, frame, calls], ack), (status, result if status >= 3 else None)


def instruction_traces(file, bill, data, stride=None):
    def line(case):
        xs, args, ack = case
        readers = [xs] if stride is None else xs
        sizes = list(map(len, readers))
        params = [sizes[0], *args[:4], *sizes[1:], *args[4:]]
        blocks = [[i * (stride or 0), *words] for i, words in enumerate(readers)]
        return "|".join(" ".join(map(str, part)) for part in [[int(ack), *params], *blocks]) + "\n"

    requests = "".join(line(case) for case, _ in data)
    name = "run" if stride is None else f"run{len(data[0][0][0])}"
    p = subprocess.run(["lake", "exe", "lorenzTrace", file, name, str(bill["ops"])], cwd=ROOT,
                       text=True, capture_output=True, input=requests, timeout=90)
    assert not p.returncode, (p.stderr, p.stdout[:500])
    rows = [json.loads(line) for line in p.stdout.splitlines()]
    assert len(rows) == len(data)
    return rows


def check_instructions(file, bill, rows, replies, meter, *, stride=None, pending=False):
    """Check a direct word guest against its oracle and the WABT instruction meter."""
    data = list(zip(rows, replies, strict=True))
    traces = instruction_traces(file, bill, data, stride)
    for ((xs, args, ack), reply), result in zip(data, traces, strict=True):
        assert result[:2] == [reply["status"], reply["sent"]], (result, reply)
        if meter:
            sizes = list(map(len, xs)) if stride is not None else [len(xs)]
            params = [sizes[0], *args[:4], *sizes[1:], *args[4:]]
            r = meter.run(xs, params, ack, limit=bill["ops"], pending=pending)
            assert result[2:] == [r.ops, r.stack, r.control], (result, r)


def replay(file, bill, data):
    traces = instruction_traces(file, bill, data)
    meter = Module(file.read_bytes()) if WABT else None
    if meter:
        assert (meter.locals, meter.pages) == (bill["locals"], bill["pages"])
        assert sum(op == "call" for op, _ in meter.code) == 1
        assert {"loop", "i32.load", "i32.store"} <= {op for op, _ in meter.code}
        for n in (4097, MASK):
            denied = meter.run([], [n, MASK, MASK, MASK, MASK])
            assert (denied.status, denied.ops, denied.loads, denied.stores) == (0, 6, 0, 0)
    received = engine(file, [case for case, _ in data]) if NODE else None
    for i, ((xs, args, ack), (status, sent)) in enumerate(data):
        observed = traces[i]
        assert observed[:2] == [status, sent], (i, observed)
        for key, cost in zip(("ops", "stack", "control"), observed[2:], strict=True):
            assert cost <= bill[key], (i, key, cost, bill)
        spent = int(sent is not None)
        expected = dict(status=status, sent=sent, spent=spent, remaining=args[3] - spent)
        if received is not None:
            assert received[i] == expected, (xs, args, ack, received[i], expected)
        if meter:
            r = meter.run(xs, [len(xs), *args], ack, limit=bill["ops"])
            assert (r.status, r.sent) == (status, sent)
            assert observed[2:] == [r.ops, r.stack, r.control], (i, r, observed)
            assert r.stack <= bill["stack"] and r.control <= bill["control"]
            assert r.loads == (len(xs) if status else 0)
            assert r.stores <= len(xs)
            if not status:
                assert r.stores == 0
            if sent is not None:
                assert r.stores == len(sent)
    assert bill["bytes"] == file.stat().st_size
    return next(traces[i][2] for i, ((xs, _, _), (status, _)) in enumerate(data)
                if len(xs) == 4096 and status == 4)


def cli_run(source, xs, args, ack, extra=()):
    csv = ",".join(map(str, xs)) or "-"
    return invoke("trace", source, csv, *args, *extra, *([] if ack else ["--refuse"]))


def trace(source, file, rows, extra=()):
    meter = Module(file.read_bytes()) if WABT else None
    for xs, args, ack in rows:
        text = cli_run(source, xs, args, ack, extra)
        if meter:
            observed = meter.run(xs, [len(xs), *args], ack)
            payload = "none" if observed.sent is None else json.dumps(observed.sent, separators=(",", ":"))
            expect(f"status={observed.status} sent={payload}", text)
            expect(f"ops={observed.ops} stack={observed.stack} control={observed.control}", text)


def host_file(tmp, file):
    if not NODE:
        return
    raw, out = tmp / "wire", tmp / "payload"
    raw.write_bytes(bytes([42, 0, 0, 7, 0, 1]))

    def publish(steps, status):
        call = [NODE, ROOT / "tools/plugin.mjs", file, "--bytes", raw, str(steps),
                "12", "1", "1", "--write", out]
        result = json.loads(subprocess.check_output(call, timeout=10))
        assert result["status"] == status and result["spent"] == int(status > 2)

    publish(58, 0)
    assert not out.exists()
    publish(59, 4)
    assert out.read_bytes() == bytes([42, 0, 7])
    out.write_bytes(b"retained")
    publish(59, 3)
    assert out.read_bytes() == b"retained"


def framing(tmp):
    unchanged = ENTRY.read_bytes()
    expect("identical admission gates", invoke("relink", ENTRY, BASE, FAST))
    expect("steps<=59 cells<=12 frames<=1", invoke("price", ENTRY, 6))
    expect("Calls needs 1", invoke("target", ENTRY, "--allow", "-", reject=True))
    expect("Calls needs 2", invoke("run", ENTRY, "-", 11, 0, 1, 2, "--allow", "Calls=1", reject=True))
    builds = []
    for variant, extra in [("first", ()), ("second", SWAP)]:
        file = tmp / f"{variant}.wasm"
        text = invoke("compile", ENTRY, file, *extra)
        expect("import=lorenz.publish", text)
        bill = report(text)
        assert len(bill) == 6
        assert text == invoke("certify", ENTRY, file, *extra)
        for key, value in bill.items():
            invoke("certify", ENTRY, file, *extra, "--" + key, value)
            expect("exceeds target limits",
                   invoke("certify", ENTRY, file, *extra, "--" + key, value - 1, reject=True))
        builds.append((file, bill, extra))
    assert ENTRY.read_bytes() == unchanged
    assert builds[0][1]["ops"] > builds[1][1]["ops"]
    invoke("certify", ENTRY, builds[0][0], *SWAP, reject=True)
    invoke("certify", ENTRY, builds[1][0], reject=True)
    data = list(samples())
    full_costs = []
    for file, bill, extra in builds:
        full_costs.append(replay(file, bill, data))
        subset = [(xs, args, ack) for (xs, args, ack), _ in data[-324::19]]
        subset += [([42, 0, 0, 7, 0, 1], [59, 12, 1, 1], True),
                   ([42, 0, 0, 7, 0, 1], [58, 12, 1, 1], True),
                   ([], [11, 0, 1, 1], True)]
        trace(ENTRY, file, subset, extra)
    # The lower deployment ceiling still costs more on 4,094 ordinary words and a terminator.
    assert full_costs == [110634, 127012], full_costs
    host_file(tmp, builds[0][0])
    # Well-typed unauthorized variants must fail even if our examples happen
    # to give the same result. Change a guard, loop, access or host operation.
    binary = builds[0][0].read_bytes()
    altered = tmp / "altered.wasm"
    for token, change in [(b"\x4b\x04\x40", b"\x4f\x04\x40"),
                          (b"\x0d\x01", b"\x0d\x00"),
                          (b"\x28\x02\x00", b"\x28\x02\x04"),
                          (b"\x20\x04\x45", b"\x20\x03\x45"),
                          (b"publish", b"discard")]:
        assert token in binary
        altered.write_bytes(binary.replace(token, change, 1))
        if shutil.which("wasm-validate"):
            subprocess.run(["wasm-validate", altered], check=True)
        invoke("certify", ENTRY, altered, reject=True)
        invoke("target", ENTRY, "--candidate", altered, reject=True)
    print(f"Two frame plugins checked on {len(data)} calls each (Node={bool(NODE)}, WABT={bool(WABT)})")


GRID = """fn adjust(word x, word y) returns word steps infer {
  return (x / y) + (x << y);
}
stream grid(mut array out, array xs, word y) returns word steps infer {
  for x in xs {
    for z in xs {
      if x < z { emit out adjust(x, y); }
    }
  }
  return len(xs);
}
plugin grid upto 128 publish with quota(Calls);
"""


CHOICE = """stream sample(mut array dst, array input, word mode) returns word steps infer {
  if mode {
    for x in input { emit dst x; }
  } else {
    emit dst 0;
    emit dst len(input);
  }
  return 1;
}
plugin sample upto 512 publish with quota(Calls);
"""


def prices(tmp):
    """Exercise both sides of an inferred maximum and both gates at powers of two."""
    src = tmp / "choice.lor"
    for extra in ("", " budget steps 3*n + 8 + bits(n) width n + 2 + bits(n)"):
        wasm = tmp / ("bits.wasm" if extra else "choice.wasm")
        src.write_text(CHOICE.replace("upto 512", "upto 512" + extra))
        quote = invoke("compile", src, wasm)
        expect("bits(n)" if extra else "cells<=n + max(n, 2)", quote)
        invoke("certify", src, wasm)
        rows = []
        expected = []
        for n in (0, 1, 2, 3, 4, 7, 8, 9, 255, 256, 257, 511, 512, 513):
            xs = list(range(n))
            work = 3*n + 12 + n.bit_length() if extra else max(3*n + 1, 4) + 8
            space = 2*n + 2 + n.bit_length() if extra else n + max(n, 2)
            for mode in (0, 1):
                for w, c in ((work, space), (work-1, space), (work, space-1)):
                    rows.append((xs, [w, c, 1, 1, mode], True))
                    accept = n <= 512 and w >= work and c >= space
                    sent = (xs if mode else [0, n]) if accept else None
                    expected.append((4 if accept else 0, sent))
        if NODE:
            for result, want in zip(engine(wasm, rows), expected, strict=True):
                assert (result["status"], result["sent"]) == want
        trace(src, wasm, rows[:24] + rows[-12:])


def exits(tmp):
    """Branch past two if labels and one loop, leaving the enclosing scan active."""
    source = tmp / "exit.lor"
    source.write_text("""stream until(mut array dst, array xs) returns word steps infer {
  for x in xs {
    for y in xs {
      if y == 42 { emit dst 7; } else if x == y { break; }
      emit dst y;
    }
    emit dst x;
    if x == 1 { break; }
  }
  return 1;
}
plugin until upto 32 publish with quota(Calls);
""")
    wasm = tmp / "exit.wasm"
    quote = invoke("compile", source, wasm)
    assert invoke("certify", source, wasm) == quote
    meter = Module(wasm.read_bytes()) if WABT else None
    cases = [
        ([], [], 0),
        ([1, 2, 3], [1], 2),
        ([5, 1, 8], [5, 5, 1], 5),
        ([42, 1, 1], [7, 42, 1, 1, 42, 7, 42, 1], 7),
    ]
    rows = []
    for xs, payload, loads in cases:
        args = [MASK, MASK, 1, 1]
        rows.append((xs, args, True))
        text = cli_run(source, xs, args, True)
        encoded = json.dumps(payload, separators=(",", ":"))
        expect(f"status=4 sent={encoded}", text)
        if meter:
            r = meter.run(xs, [len(xs), *args], limit=report(quote)["ops"])
            assert (r.loads, r.stores, r.sent) == (loads, len(payload), payload)
            expect(f"ops={r.ops} stack={r.stack} control={r.control}", text)
    if NODE:
        assert [r["sent"] for r in engine(wasm, rows)] == [p for _, p, _ in cases]

    # This is a well-typed branch that lands one label too far out.
    code = wasm.read_bytes()
    assert b"\x0c\x03" in code
    wrong = tmp / "wrong-label.wasm"
    wrong.write_bytes(code.replace(b"\x0c\x03", b"\x0c\x04", 1))
    if shutil.which("wasm-validate"):
        subprocess.run(["wasm-validate", wrong], check=True)
    invoke("certify", source, wrong, reject=True)
    source.write_text(source.read_text().replace("return 1;", "break; return 1;"))
    expect("break outside", invoke("compile", source, tmp / "outside.wasm", reject=True))


def independent(tmp):
    """A different plugin, a word argument, linked helpers and nested scans."""
    src, wasm = tmp / "grid.lor", tmp / "grid.wasm"
    src.write_text(GRID)
    bill = report(invoke("compile", src, wasm))
    assert bill["pages"] == 2
    rows = []
    for n in (0, 1, 2, 11, 100, 128, 129):
        for y in (0, 1, 32, MASK):
            xs = [i * 10000003 & MASK for i in range(n)]
            args = [n * (16*n + 2) + 7, n + n*n, 1, 1, y]
            rows.append((xs, args, True))
    if NODE:
        for (xs, args, _), result in zip(rows, engine(wasm, rows), strict=True):
            y = args[-1]
            expected = [((x // y if y else 0) + (x << y if y < 32 else 0)) & MASK
                        for x in xs for z in xs if x < z]
            assert result["status"] == (0 if len(xs) > 128 else 4 if xs else 1)
            assert result["sent"] == (expected if 0 < len(xs) <= 128 else None)
    trace(src, wasm, rows[:16] + [rows[-1]])
    expect("word arguments", invoke("run", src, "1,2", 100, 6, 1, 1, reject=True))

    # Exercise both the mathematical allowance and the physical address limits.
    for bad, message in [
        (GRID.replace("128", "100000"), "step budget exceeds a 32-bit word"),
        (GRID.replace("128", "1073741824"), "input region exceeds"),
        (GRID.replace("128", "32768").replace("emit out adjust(x, y);", "emit out x;")
         .replace("if x < z { emit out x; }", "emit out x;"), "address space"),
        (GRID.replace("quota(Calls)", "quota(Other)"), "quota(Calls)"),
        (GRID.replace("upto 128", "upto 128 budget steps 1 width n"), "cannot prove"),
        (GRID + "pool {}", "unexpected tokens"),
    ]:
        src.write_text(bad)
        expect(message, invoke("target", src, reject=True))


if __name__ == "__main__":
    if shutil.which("wat2wasm") and WABT:
        check_meter()
    with TemporaryDirectory() as folder:
        framing(Path(folder))
        independent(Path(folder))
        prices(Path(folder))
        exits(Path(folder))
