"""Compare fresh-owner rewrites with independent prices, the typed evaluator and Wasm."""
import argparse
from itertools import accumulate
import json
import os
from pathlib import Path
import random
from shutil import copyfile
import subprocess
from tempfile import TemporaryDirectory

import source
from owner_compile import DRIVER, LIMIT, quote
from plugin_meter import MASK, Module
from plugins import NODE, ROOT, WABT, engine, invoke, report

VARIANTS = """use "codec.lorlib";
export decodeFrom, bias;

fn shift(mut array data, word delta) steps infer {
  for item in data { set item = item + delta + len(data); }
}
proc decodeFrom(array data, word start) { call decode(data, start); }
// The loan sees the committed suffix in both the visits and len(data).
proc bias(array words, word delta) returns ((array | array) words) {
  issue words 2;
  match words {
    left  { fill words 7; call shift(words, delta); left words array; }
    right { right words array; }
  }
}
"""
WIDTH = {"insort_right": 1, "bias": 2}


def model(name, xs, word, cells):
    """The entire initialized result followed by tag, capacity and three peak/refund pairs."""
    n = len(xs)
    if name in WIDTH:
        width = WIDTH[name]
        cap = max(n+width, 2*n)
        if cells < n + 1 + cap:
            # A refused resize returns the original owner. Its step debit is
            # staging plus three even though the caller must cover the draw.
            return [*xs, 2, n, 2*n+6+width, n+width, n+1, 0, 1, 1]
        if name == "bias":
            data = [(x+word+n+2) & MASK for x in [*xs, 7, 7]]
            steps = 9*n + 26
        else:
            data, carry, steps = [], word, 7*n + 18
            for x in [*xs, MASK]:
                if x > carry:
                    steps += 6
                    x, carry = carry, x
                data.append(x)
            if xs == sorted(xs):
                assert data == sorted([*xs, word])
        return [*data, 1, cap, steps, 0, n+1+cap, n, 2, 2]

    if name == "encodeFrom":
        data = [(x-y) & MASK for x, y in zip(xs, [word, *xs])]
        steps = 10*n + 7
    else:
        assert name == "decodeFrom"
        data = [(word+s) & MASK for s in accumulate(xs)]
        steps = 8*n + 7
    return [*data, 0, n, steps, 0, n+1, 0, 2, 2]


def samples(name):
    rng = random.Random(1938)
    inputs = [([0, MASK, 0, 1], MASK), ([], 0), ([], MASK), ([1], 0),
              ([0, 1, 2], 0), ([2, 1, 0], 0), ([1, 1, 1], 1), ([MASK, MASK], MASK)]
    for n in (9, LIMIT, 2, 5):
        inputs.append(([rng.getrandbits(32) for _ in range(n)], rng.getrandbits(32)))
    for xs, word in inputs:
        n = len(xs)
        rooms = {n, n+1, MASK}
        if name in WIDTH:
            cut = n + 1 + max(n+WIDTH[name], 2*n)
            rooms.update((cut-1, cut, cut+1))
        for cells in sorted(rooms):
            packet = model(name, xs, word, cells)
            steps, room, frames = packet[-6::2]
            grants = {(MASK, MASK)}
            if cells >= room:
                grants.update(((steps, frames), (steps-1, frames), (steps, frames-1), (n+2, frames)))
                if name == "insort_right" and n == 3:
                    # At 51 steps the reversed triple fits but the sorted one
                    # does not. At 13, one more cell can replace right by denial.
                    grants.update(((51, 2), (13, 2)))
            for fuel, depth in sorted(grants):
                fits = steps <= fuel and room <= cells and frames <= depth
                yield xs, [fuel, cells, depth, word], packet if fits else None


def driver(path, groups):
    rows = [(name, xs, args, packet) for name, cases in groups.items() for xs, args, packet in cases]
    requests = [" ".join([name, ",".join(map(str, xs)) or "-", *map(str, args)])
                for name, xs, args, _ in rows]
    run = subprocess.run(["lake", "env", "lean", "--run", DRIVER / "Run.lean", path],
                         cwd=ROOT, env=dict(os.environ, LEAN_NUM_THREADS="1"),
                         input="\n".join(requests)+"\n", text=True, stdout=subprocess.PIPE,
                         check=True, timeout=60)
    for row, line in zip(rows, run.stdout.splitlines(), strict=True):
        name, xs, args, packet = row
        n = len(xs)
        if packet is None:
            gate = "staging" if args[0] < n+3 or args[1] < n+1 else "call"
            assert line.startswith(f"denied {gate} "), (row, line)
            continue
        tag, *parts = line.split()
        assert tag in ("array", "left", "right"), (row, line)
        fields = dict(part.split("=") for part in parts)
        steps, cells, frames = map(int, fields["total"].split(","))
        got = [*json.loads(fields["data"]), ("array", "left", "right").index(tag),
               int(fields["cap"]), steps, steps-int(fields["work"]),
               cells, cells-int(fields["live"]), frames, frames]
        assert got == packet, (name, xs, args, got, packet)


def replay(wasm, meter, quotes, cases):
    rows, replies, tried = [], [], set()

    def offer(xs, args, outer, packet, ack=True, short=None):
        calls = outer[3]
        status = 0 if short else 1 if packet is None else 2 if not calls else 4 if ack else 3
        sent = packet if status >= 3 else None
        spent = int(sent is not None)
        rows.append((xs, outer + args, ack))
        replies.append(dict(status=status, sent=sent, spent=spent, remaining=calls-spent))
        if meter:
            n = len(xs)
            guest = quotes[min(n, LIMIT)]["guest"]
            reads, writes = [], []
            got = meter.run(xs, [n, *outer, *args], ack, limit=guest["ops"],
                            reads=reads, writes=writes)
            assert (got.status, got.sent) == (status, sent), (wasm.name, rows[-1], got, sent)
            assert got.stack <= guest["stack"] and got.control <= guest["control"]
            if short:
                assert not reads and not writes
                if short != "length":
                    assert got.ops <= guest["denialOps"][short]
            if spent:
                assert reads == [(0, 4*i) for i in range(n)]
                assert writes == [meter.scratch + 4*i for i in range(len(sent))]

    axes = ("steps", "cells", "frames", "calls")
    for xs, args, packet in cases:
        outer = [quotes[len(xs)]["source"][key] for key in axes]
        offer(xs, args, outer, packet)
        # On an empty rewrite, an eight-word footer still requires one credit.
        key = (packet[-8] if packet else None, bool(xs))
        if key not in tried:
            tried.add(key)
            for i, axis in enumerate(axes[:3]):
                short = outer.copy()
                short[i] -= 1
                offer(xs, args, short, packet, short=axis)
            offer(xs, args, [*outer[:3], 0], packet)
            offer(xs, args, [*outer[:3], 2], packet, ack=False)
    offer([0]*(LIMIT+1), [MASK]*4, [MASK]*4, None, short="length")
    if NODE:
        got = engine(wasm, rows)
        for row, actual, expected in zip(rows, got, replies, strict=True):
            assert actual == expected, (wasm.name, row, actual, expected)
    return len(rows)


def one_page(tmp):
    # A page holds 16,384 words, shared by the reader and the complete
    # replacement with its footer. The logical allocation is independent.
    path = DRIVER / "cases.lorlib"
    for name, n in [("encodeFrom", 8188), ("insort_right", 8187)]:
        wasm = tmp / f"{name}-page.wasm"
        options = ("--owner", name, "--pages", 1)
        text = invoke("compile", path, wasm, *options, "--upto", n)
        assert report(text)["pages"] == 1
        invoke("target", path, *options, "--upto", n+1, reject=True)
        data = quote(path, wasm, (*options, "--upto", n), n)
        outer = [data["source"][key] for key in ("steps", "cells", "frames", "calls")]
        xs = list(range(1, n+1))
        packet = model(name, xs, 0, MASK)
        assert outer[1] == n + len(packet)
        need, room, frames = packet[-6::2]
        request = [*outer, need, room, frames, 0]
        short = [*outer, need-1, room, frames, 0]
        if WABT:
            meter = Module(wasm.read_bytes())
            writes = []
            got = meter.run(xs, [n, *request], True, limit=data["guest"]["ops"], writes=writes)
            assert (got.status, got.sent) == (4, packet)
            assert got.loads == n and writes[-1] == 4*(outer[1]-1)
        if NODE:
            ok, denied = engine(wasm, [(xs, request, True), (xs, short, True)])
            assert ok == dict(status=4, sent=packet, spent=1, remaining=0)
            assert denied == dict(status=1, sent=None, spent=0, remaining=1)


def check(tmp):
    one_page(tmp)
    variant = tmp / "rewrite.lorlib"
    copyfile(ROOT / "lib/codec.lorlib", tmp / "codec.lorlib")
    variant.write_text(VARIANTS)
    count = 0
    for path, names in ((DRIVER / "cases.lorlib", ("insort_right", "encodeFrom")),
                        (variant, ("decodeFrom", "bias"))):
        groups = {name: list(samples(name)) for name in names}
        driver(path, groups)
        for name, cases in groups.items():
            wasm = tmp / f"{name}.wasm"
            options = ("--owner", name, "--upto", LIMIT)
            text = invoke("compile", path, wasm, *options)
            assert text == invoke("certify", path, wasm, *options)
            meter = Module(wasm.read_bytes()) if WABT else None
            lengths = sorted({len(xs) for xs, _, _ in cases})
            quotes = {n: quote(path, wasm, options, n) for n in lengths}
            for q in quotes.values():
                assert q["ownerABI"] == "rewrite-v1" and q["wordCount"] == 4
                assert q["guest"]["ops"] <= report(text)["ops"]
            count += replay(wasm, meter, quotes, cases)
    # Matching signatures and bounds cannot substitute a different scan.
    invoke("certify", variant, tmp / "encodeFrom.wasm", "--owner", "decodeFrom",
           "--upto", LIMIT, reject=True)
    print(f"Checked {count} owner rewrites and two full-page boundaries (Node={bool(NODE)}, WABT meter={bool(WABT)})")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lorenz", type=Path, default=ROOT / ".lake/build/bin/lorenz")
    source.CLI = parser.parse_args().lorenz.resolve()
    with TemporaryDirectory() as folder:
        check(Path(folder))
