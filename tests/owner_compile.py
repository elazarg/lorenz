"""Compare compiled fresh-owner calls with the typed evaluator and its resource receipts."""
import argparse
import json
import os
from pathlib import Path
import random
import subprocess
from tempfile import TemporaryDirectory

import source
from plugin_meter import MASK, Module
from plugins import NODE, ROOT, WABT, engine, expect, invoke, report

DRIVER = ROOT / "experiments/review/owners"
LOG = ROOT / "examples/log"
LIMIT = 257

# Reverse the scalar positions, change the maximum width and compute the
# appended value before the width argument becomes a flag. Give another
# export the same signature but a completely different implementation.
VARIANTS = """export scaled, decline, mark;
proc scaled(array data, word sample, word times) returns ((array | array) data) {
  reserve data times upto 7 {
    fill data sample * times + 1;
    set times = 1;
  } else { set times = 0; }
  if times { left data array; } else { right data array; }
}

proc decline(array data, word sample, word times) returns ((array | array) data) {
  right data array;
}

proc mark(array data, word value) {
  issue data 3;
  match data { left { cancel data; } right {} }
  push data value + 1;
}
"""


def samples(name):
    rng = random.Random(5791)
    for n in (1, 0, 2, 9, LIMIT, 5):
        xs = [1] if n == 1 else [rng.getrandbits(32) for _ in range(n)]
        if name == "appendSamples":
            params = [(w, MASK) for w in (4, 5, 0, 1, MASK)]
        elif name == "scaled":
            params = [(MASK, w) for w in (7, 8, 0, 2, MASK)]
        else:
            params = {"appendPair": [(11, 17), (MASK, 0)], "preallocate": [()],
                      "decline": [(MASK, 7)], "mark": [(MASK,), (19,)]}[name]
        for words in params:
            width = words[0] if name == "appendSamples" else words[1] if name == "scaled" else 1
            if name == "mark":
                width = 3
            # Resizing a dense owner temporarily keeps the old allocation.
            need = n + 1 + max(n+width, 2*n)
            rooms = {n, n+1, n+2, MASK}
            if need < MASK:
                rooms.update((need-1, need, need+1))
            if n <= 1:
                rooms.update((3, 4, 6, 7, 8))
            for cells in sorted(rooms):
                yield xs, [MASK, cells, MASK, *words]
        # Cover insufficient staging, frame exhaustion and exact step gates.
        words = params[0]
        yield xs, [n+2, MASK, MASK, *words]
        yield xs, [MASK, MASK, 0, *words]
        if n == 1:
            for steps in range(4, 29):
                yield xs, [steps, 8, 2, *words]
            yield xs, [MASK, 4, 1, *words]
        # Values and budgets independent of the thresholds above.
        for _ in range(3):
            yield xs, [rng.getrandbits(32) for _ in range(3+len(words))]


def receipt(xs, args, line):
    if line.startswith("inconclusive:"):
        raise RuntimeError(f"owner evaluator exhausted, no source verdict for {args}")
    if line.startswith(("denied staging ", "denied call ")):
        return None
    tag, *parts = line.split()
    assert tag in ("array", "left", "right"), line
    fields = dict(part.split("=") for part in parts)
    data, cap = json.loads(fields["data"]), int(fields["cap"])
    assert data[:len(xs)] == xs and len(data) <= cap
    stage, call, total = [list(map(int, fields[k].split(","))) for k in ("stage", "call", "total")]
    assert stage == [len(xs)+3, len(xs)+1, 0]
    assert total == [a+b for a, b in zip(stage, call, strict=True)]
    assert all(x <= grant for x, grant in zip(total, args[:3], strict=True))
    steps, cells, frames = total
    work, live = int(fields["work"]), int(fields["live"])
    assert live == cap + 1 and live <= cells and work <= steps
    # The ABI gives back peak minus net, including all temporary frames.
    return [{"array": 0, "left": 1, "right": 2}[tag], cap, steps, steps-work,
            cells, cells-live, frames, frames, *data[len(xs):]]


def driver(path, names):
    cases = [(name, xs, args) for name in names for xs, args in samples(name)]
    lines = [" ".join([name, ",".join(map(str, xs)) or "-", *map(str, args)])
             for name, xs, args in cases]
    run = subprocess.run(["lake", "env", "lean", "--run", DRIVER / "Run.lean", path],
                         cwd=ROOT, env=dict(os.environ, LEAN_NUM_THREADS="1"),
                         input="\n".join(lines)+"\n", text=True, stdout=subprocess.PIPE,
                         check=True, timeout=60)
    groups = {name: [] for name in names}
    for (name, xs, args), line in zip(cases, run.stdout.splitlines(), strict=True):
        groups[name].append((xs, args, receipt(xs, args, line)))
    return groups


def landmarks(path, name, cases):
    def at(cells, *words):
        return next(p for xs, args, p in cases if xs == [1] and args == [MASK, cells, MASK, *words])

    if name == "appendSamples":
        assert at(7, 4, MASK)[0] == (1 if path.stem == "direct" else 2)
        assert at(8, 4, MASK)[8:] == [MASK]*4
        assert at(MASK, 5, MASK)[0] == at(MASK, MASK, MASK)[0] == 2
        assert at(MASK, 0, MASK)[0] == 1
    elif name == "preallocate":
        # Cancellation refunds a step but keeps the enlarged allocation.
        assert at(4) == [0, 2, 9, 1, 4, 1, 1, 1]
    elif name == "appendPair":
        # The first append is visible even when the second one fails.
        assert at(4, 11, 17) == [2, 2, 20, 2, 4, 1, 2, 2, 11]
        assert at(7, 11, 17)[8:] == [11, 17]
    elif name == "scaled":
        assert at(MASK, MASK, 7)[8:] == [(-6) & MASK]*7
        assert at(MASK, MASK, 8)[0] == 2


def quote(path, wasm, options, n):
    args = ("certify", path, wasm, *options, "--lengths", n, "--quote-json")
    data = json.loads(invoke(*args))
    assert data["lengths"] == [n] and data["source"]["calls"] == 1
    assert data["guest"]["bytes"] == wasm.stat().st_size
    return data


def replay(wasm, meter, quotes, cases):
    rows, replies = [], []
    tried = set()

    def offer(xs, words, outer, packet, ack=True, short=None):
        calls = outer[3]
        status = (0 if short else 1 if packet is None else 2 if not calls else 4 if ack else 3)
        sent = packet if status >= 3 else None
        spent = int(sent is not None)
        rows.append((xs, outer + words, ack))
        replies.append(dict(status=status, sent=sent, spent=spent, remaining=calls-spent))
        if meter:
            n = len(xs)
            guest = quotes[min(n, LIMIT)]["guest"]
            writes = []
            got = meter.run(xs, [n, *outer, *words], ack, limit=guest["ops"], writes=writes)
            assert (got.status, got.sent) == (status, sent), (wasm.name, n, words, got, sent)
            assert got.stack <= guest["stack"] and got.control <= guest["control"]
            if short:
                assert got.loads == got.stores == 0
                if short != "length":
                    assert got.ops <= guest["denialOps"][short]
            if spent:
                assert writes == [meter.scratch + 4*i for i in range(len(sent))]

    for xs, words, packet in cases:
        data = quotes[len(xs)]
        assert data["wordCount"] == len(words)
        axes = ("steps", "cells", "frames", "calls")
        outer = [data["source"][k] for k in axes]
        offer(xs, words, outer, packet)
        tag = packet[0] if packet else None
        if tag not in tried:
            tried.add(tag)
            for i, axis in enumerate(axes[:3]):
                short = outer.copy()
                short[i] -= 1
                offer(xs, words, short, packet, short=axis)
            offer(xs, words, [*outer[:3], 0], packet)
            offer(xs, words, [*outer[:3], 2], packet, ack=False)
    # The length gate precedes any attempt to stage a larger input.
    offer([0]*(LIMIT+1), words, [MASK]*4, None, short="length")
    if NODE:
        got = engine(wasm, rows)
        for row, actual, expected in zip(rows, got, replies, strict=True):
            assert actual == expected, (wasm.name, row, actual, expected)
    return len(rows)


def compile_owner(tmp, path, name, cases):
    landmarks(path, name, cases)
    wasm = tmp / f"{path.stem}-{name}.wasm"
    options = ("--owner", name, "--upto", LIMIT)
    text = invoke("compile", path, wasm, *options)
    assert report(text) == report(invoke("target", path, *options))
    assert text == invoke("certify", path, wasm, *options)
    meter = Module(wasm.read_bytes()) if WABT else None
    quotes = {n: quote(path, wasm, options, n) for n in sorted({len(xs) for xs, _, _ in cases})}
    assert all(q["guest"]["ops"] <= report(text)["ops"] for q in quotes.values())
    invoke("certify", path, wasm, *options, "--lengths", LIMIT+1, reject=True)
    invoke("certify", path, wasm, "--owner", name, "--upto", LIMIT-1, reject=True)
    return replay(wasm, meter, quotes, cases)


def reject_unsupported(tmp):
    path = LOG / "direct.lorlib"
    select = ("--owner", "appendSamples")
    bound = ("--upto", LIMIT)
    base = (*select, *bound)
    for args, reason in (
        (select, "--owner requires --upto"),
        (bound, "--upto requires --owner"),
        ((*base, *bound), "duplicate --upto"),
        ((*base, "--from-header"), "--owner requires a procedure library"),
        ((*base, "--word", "appendSamples"), "--owner requires a procedure library"),
        ((*base, "--replace", path, path), "cannot replace the client itself"),
        ((*base, "--ops", 1), "exceeds target limits"),
        ((*base, "--allow", "Calls=0"), "Calls needs 1"),
    ):
        expect(reason, invoke("target", path, *args, reject=True))
    expect("--owner requires a library",
           invoke("target", ROOT / "examples/plugins/receive.lor", *base, reject=True))

    # Each of these is a valid library. Some lack an eligible export,
    # others exhaust compiler budgets with very little source text.
    code = tmp / "limited.lorlib"
    for program, reason in (
        ("export y; proc y(array a) {} proc x(array a) {}", "unknown exported procedure"),
        ("export x; proc x(array a, array b) {}", "cannot lower"),
        ("export x; proc x(array a, array b, array c) {}", "one or two arrays followed by word arguments"),
        ("export x; proc x(array a) returns (array a, array b) { array b; }", "array or (array | array)"),
        ("export x; proc x(array a, word n) {" +
         "reserve a n upto 1 { cancel a; } else {}\n"*9 + "}", "symbolic visits"),
        ("export x; proc x(array a, word n) {" +
         "set n = n + n;\n"*22 + "push a n; }", "scalar fragment and budget"),
    ):
        code.write_text(program + "\n")
        invoke("interface", code)
        dest = tmp / "unsupported.wasm"
        expect(reason, invoke("compile", code, dest, "--owner", "x", *bound, reject=True))
        assert not dest.exists()


def check(tmp):
    reject_unsupported(tmp)
    variants = tmp / "variants.lorlib"
    variants.write_text(VARIANTS)
    batch = [(LOG / "direct.lorlib", ["appendSamples"]),
             (LOG / "buffered.lorlib", ["appendSamples"]),
             (DRIVER / "cases.lorlib", ["preallocate", "appendPair"]),
             (variants, ["scaled", "decline", "mark"])]
    count = 0
    for path, names in batch:
        for name, cases in driver(path, names).items():
            count += compile_owner(tmp, path, name, cases)
    # Reuse the same name and signature, but alter the allocation policy.
    invoke("certify", LOG / "buffered.lorlib", tmp / "direct-appendSamples.wasm",
           "--owner", "appendSamples", "--upto", LIMIT, reject=True)
    error = invoke("target", DRIVER / "cases.lorlib", "--owner", "sortWords", "--upto", LIMIT,
                   reject=True)
    expect("unsupported", error)
    print(f"Checked {count} owner calls (Node={bool(NODE)}, WABT meter={bool(WABT)})")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lorenz", type=Path, default=ROOT / ".lake/build/bin/lorenz")
    source.CLI = parser.parse_args().lorenz.resolve()
    with TemporaryDirectory() as folder:
        check(Path(folder))
