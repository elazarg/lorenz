"""Exercise shared gate computations on fresh input shapes and word arguments."""
import argparse
import json
import shutil
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

import source
from plugin_readers import node
from plugin_chain import compare
from plugin_meter import MASK, Module
from plugins import EX, NODE, WABT, engine, expect, invoke, report

CASCADE = EX / "cascade.lor"
WINDOW = EX / "window.lor"


def csv(xs):
    return ",".join(map(str, xs))


def scan(n, cap, body, fixed):
    # Each test costs two, including the zero probe if fuel remains.
    return min(n, cap)*body + 2*min(n+1, cap) + fixed


def sensor(data, words):
    recent, clean, smooth, floor, rises, requested = words
    # Quote each pass at the previous bound even when samples are missing.
    a = min(len(data), recent, 512)
    b = min(a, clean, 384)
    c = min(b, smooth, 256)
    d = min(c, rises, 160)
    k = min(d, requested, 512)
    steps = (scan(len(data), 512, 9, 13) + scan(a, 384, 12, 13)
             + scan(b, 256, 17, 15) + scan(c, 160, 23, 15)
             + 240*d + 2655 + k*(11*k + 16) + 7 + 14)
    price = (steps, len(data) + a + b, csv([a, b, c, d, k]))

    samples = [min(x, 65535) for x in data[::-1][:b] if x != MASK][:c]
    means = [(x+y)//2 for x, y in zip(samples, samples[1:])][:d]
    jumps = [x-y for x, y in zip(means, means[1:]) if x > y and x-y >= floor]
    payload = sorted(jumps, reverse=True)[:requested] if requested <= 512 else None
    return data, words, price, payload


def readings():
    data = [2, 30, 3, 7, 20, 6, MASK, 9, 31, 7]
    first = sensor(data, [10, 10, 10, 2, 10, 4])
    assert first[-1] == [13, 8]
    yield first
    yield sensor(data, [10, 10, 10, 9, 10, 4])
    yield sensor(data, [10, 9, 7, 0, 5, 1])
    yield sensor(data, [6, 10, 10, 0, 10, 2])
    yield sensor(data, [10, 10, 10, 0, 0, 4])
    yield sensor(data, [10, 10, 10, 0, 10, MASK])
    yield sensor([], [MASK]*5 + [0])
    yield sensor(list(range(32)), [32, 32, 32, 1, 32, 8])
    yield sensor([MASK, 80000, 1, 2, 0, 45, 17, 0]*512, [MASK, MASK, MASK, 2, MASK, 8])
    yield first


def windows():
    data = [i % 5 for i in range(16)]
    for words in ([1, 12, 2, 8, 1, 7, 0, 5, 1, 3], [0, 16]*5,
                  [0, 16]*4 + [MASK, 1], [0, 16]*4 + [16, 0]):
        xs, widths = data, []
        for start, count in zip(words[::2], words[1::2]):
            widths.append(min(widths[-1] if widths else len(data), count, 512))
            if xs is None or count > 512 or start + count > len(xs):
                xs = None
            else:
                xs = xs[start:start+count]
        n = widths[-1]
        copy = sum(scan(m, 512, 10, 29) for m in [len(data), *widths[:-1]])
        price = (copy + n*(10*n + 14) + 5 + 14, len(data) + sum(widths[:2]), csv(widths))
        yield data, words, price, None if xs is None else list(dict.fromkeys(xs))


# Adjacent widths vary independently. The last pass has no handoff cap.
FILL = """stream fill(mut array out, array xs, word count) returns word
    budget steps 128 width 12 {
  repeat min(count, 12) { emit out len(xs); }
  return 1;
}
plugin fill upto 16""" + " width <= arg(0) then fill"*63 + " publish with quota(Calls);"


def peaks():
    for position, second in ((0, 11), (31, 7), (61, 4), (62, 3)):
        words = [1]*64
        words[position:position+2] = [MASK, second]
        widths = [min(x, 12) for x in words[:-1]] + [12]
        peak = max(a+b for a, b in zip(widths, widths[1:]))
        yield [9], words, (64*128 + 130, 1 + peak, csv(widths[:-1])), [widths[-2]]*words[-1]


def mutations(tmp, wasm):
    # All local indices are valid i32s. The first two edits break the
    # assignment order. The last reads a different, initialized parameter
    # and can only be ruled out by checking against the source contract.
    data = wasm.read_bytes()
    site = bytes.fromhex("05 20 05 0b 21 0b 20 0b 41 80 03")
    assert data.count(site) == 1
    bad = tmp / "bad-price.wasm"
    for index, slot, ordered in [(5, 5, False), (7, 12, False), (2, 6, True)]:
        code = data.replace(site, site[:index] + bytes([slot]) + site[index+1:])
        bad.write_bytes(code)
        if shutil.which("wasm-validate"):
            subprocess.run(["wasm-validate", bad], check=True, timeout=10)
        expect("invalid Lorenz WebAssembly", invoke("certify", CASCADE, bad, reject=True))
        if ordered:
            continue
        if NODE:
            expect("unexpected Lorenz plugin header",
                   node(bad, "1", 0, 0, 0, 0, *([0]*6), reject=True))
        if WABT:
            try:
                Module(code)
            except ValueError as error:
                assert "admission" in str(error)
            else:
                raise AssertionError("invalid price assignment accepted")


def delay(tmp, wasm, case):
    # Reconstruct the original gate by moving the assignments before
    # the step check. The body and section lengths stay the same.
    b = wasm.read_bytes()
    start = b.index(bytes.fromhex("21 0f 20 01")) + 2
    split = b.index(bytes.fromhex("49 04 40 41 00 0f 0b"), start) + 7
    end = b.index(bytes.fromhex("21 13 20 02"), split) + 2
    eager = tmp / "eager.wasm"
    eager.write_bytes(b[:start] + b[split:end] + b[start:split] + b[end:])
    data, words, (steps, cells, _), payload = case
    quotes = []
    for image, missing, limit in ((eager, 158, 178), (wasm, 116, 136)):
        q = json.loads(invoke("certify", CASCADE, image, "--lengths", len(data),
                              "--words", csv(words), "--quote-json"))
        assert q["guest"]["denialOps"].pop("steps") == limit
        quotes.append(q)
        meter = Module(image.read_bytes()) if WABT else None
        for grant, ops in ((steps-1, missing), (steps, 4329)):
            args = [grant, cells, 1, 1, *words]
            tag = 4 if grant == steps else 0
            run = invoke("trace", CASCADE, "--wasm", image, csv(data), *args)
            expect(f"status={tag} ", run)
            assert report(run)["ops"] == ops
            if meter:
                r = meter.run(data, [len(data), *args], pending=True)
                assert (r.status, r.ops) == (tag, ops)
            if NODE:
                assert node(image, csv(data), *args)["sent"] == (payload if tag else None)
    assert quotes[0] == quotes[1]
    # A well-typed local.get cannot read an assignment moved past it.
    target = b.index(bytes.fromhex("20 0f 41 0b"), start, split)
    late = tmp / "too-early.wasm"
    late.write_bytes(b[:target+1] + b"\x13" + b[target+2:])
    expect("invalid Lorenz WebAssembly", invoke("certify", CASCADE, late, reject=True))
    if NODE:
        expect("unexpected Lorenz plugin header",
               node(late, csv(data), steps, cells, 1, 1, *words, reject=True))


def limits(src, wasm, meter, case):
    data, words, (steps, cells, _), _ = case
    req = ["certify", src, wasm, "--lengths", len(data), "--words", csv(words)]
    q = json.loads(invoke(*req, "--quote-json"))
    assert q["source"] == dict(steps=steps, cells=cells, frames=1, calls=1)
    assert q["words"] == words
    cost = q["guest"]
    invoke(*req, "--request-ops", cost["ops"])
    # Asking for more winners changes only the last handoff and its consumer.
    wider = [*req[:-1], csv([*words[:-1], 8])]
    expect("--request-ops allows", invoke(*wider, "--request-ops", cost["ops"], reject=True))
    expect("--request-ops allows", invoke(*req, "--request-ops", cost["ops"]-1, reject=True))
    for i, axis in enumerate(("steps", "cells", "frames")):
        grant = [steps, cells, 1, 1]
        grant[i] -= 1
        text = invoke("trace", src, "--wasm", wasm, csv(data), *grant, *words)
        expect("status=0 sent=none spent=0", text)
        expect("work=0 cells=0 frames=0", text)
        actual = report(text)["ops"]
        assert actual <= cost["denialOps"][axis]
        if meter:
            r = meter.run([], [len(data), *grant, *words])
            assert (r.status, r.ops, r.loads, r.stores) == (0, actual, 0, 0)


def run(tmp, src, requests, *, shared=True):
    wasm = tmp / (src.stem + ".wasm")
    opts = ("--pages", 1, "--bytes", 8192) if src == CASCADE else ("--pages", 1)
    build = opts if shared else (*opts, "--baseline")
    text = invoke("compile", src, wasm, *build)
    assert text == invoke("certify", src, wasm, *opts)
    bill = report(text)
    meter = Module(wasm.read_bytes()) if WABT else None
    if meter:
        assert meter.locals == bill["locals"]
        # The wrapper already needs one local to forward the actual length.
        assert (meter.functions[0].locals > meter.arity + 1) == shared
        denied = meter.run([], [MASK]*meter.arity)
        assert (denied.status, denied.ops, denied.loads, denied.stores) == (0, 6, 0, 0)

    rows, replies = [], []
    for i, case in enumerate(requests):
        if not i and src == CASCADE:
            mutations(tmp, wasm)
            delay(tmp, wasm, case)
            limits(src, wasm, meter, case)
        data, words, price, payload = case
        if not i and src.stem == "independent":
            # This budget is constant. No scratch calculation belongs
            # on the step-refusal path, even for a 64-stage pipeline.
            q = json.loads(invoke("certify", src, wasm, "--lengths", len(data),
                                  "--words", csv(words), "--quote-json"))
            assert q["guest"]["denialOps"]["steps"] == 138
            trace = invoke("trace", src, "--wasm", wasm, csv(data), 0, 0, 0, 0, *words)
            assert report(trace)["ops"] == 138
        for _ in compare(src, wasm, (), meter, bill, rows, replies, [data], words, price, payload,
                         priced=True, pending=src == CASCADE, trace=not i or not (NODE or meter)):
            pass
    if NODE:
        assert engine(wasm, rows) == replies
    print(f"Checked {len(rows)} requests against {src.name}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lorenz", type=Path, default=source.ROOT / ".lake/build/bin/lorenz")
    source.CLI = parser.parse_args().lorenz.resolve()
    with TemporaryDirectory() as folder:
        tmp = Path(folder)
        run(tmp, CASCADE, readings())
        # Compare a single inlined reference with five windows feeding the same consumer.
        run(tmp, WINDOW, [([2, 1, 1], [0, 3], (scan(3, 512, 10, 29) + 11 + 3*44, 9, 3), [2, 1])], shared=False)
        repeated = tmp / "windows.lor"
        stages = "then window width <= arg(1) "*4 + "then distinct"
        repeated.write_text(WINDOW.read_text().replace("then distinct", stages))
        run(tmp, repeated, windows())
        independent = tmp / "independent.lor"
        independent.write_text(FILL)
        run(tmp, independent, peaks())
