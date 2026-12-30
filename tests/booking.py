"""Compare both warehouse binaries with their proofs and exercise denial before input."""
from itertools import product
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from embedded import image
from plugins import MASK, NODE, WABT, Module, engine, expect, invoke, report, ROOT

PAIR = ROOT / "experiments/review/booking/attempts/4"
CLIENT = PAIR / "design/client.lor"
REPLACE = ("--replace", PAIR / "design/bins.lorlib", PAIR / "supply/swap.lorlib")


def grant(n, m):
    # Include the four plugin steps outside the stream price.
    return 9*(n//3)*m + 88*(n//3) + 32*m + 68, n + m + 2*(n//3), 1


def denials():
    for n, m in product([0, 1, 2, 3, 6, 72, 9599, 9600], [0, 1, 12, 128]):
        steps, cells, frames = grant(n, m)
        for i, axis in enumerate(("steps", "cells", "frames")):
            budget = [steps, cells, frames]
            if budget[i]:
                budget[i] -= 1
                yield axis, [n, *budget, 1, m, 1]
    for n, m in [(9601, 0), (0, 129), (MASK, 1), (0, MASK), (MASK, MASK)]:
        yield "length", [n, MASK, MASK, MASK, 1, m, MASK]


def check_denied(wasm, meter, flags):
    queries = list(denials())
    if NODE:
        # Bypass host validation so even impossible lengths reach the real guest.
        code = """
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
const binary = readFileSync(process.argv[1])
const imports = {lorenz:{publish:() => assert.fail('unexpected publication')}}
const {instance:{exports:{memory,run2}}} = await WebAssembly.instantiate(binary, imports)
const page = new Uint8Array(memory.buffer).fill(0xab)
for (const args of JSON.parse(readFileSync(0,'utf8'))) assert.equal(run2(...args),0)
assert(page.every(x => x === 0xab))
"""
        subprocess.run([NODE, "--input-type=module", "-e", code, wasm], cwd=ROOT, check=True,
                       timeout=30, text=True, input=json.dumps([args for _, args in queries]))
    if meter:
        caps = json.loads(invoke("certify", CLIENT, wasm, *flags, "--lengths", "6,1",
                                 "--quote-json"))["guest"]["denialOps"]
        for axis, args in queries:
            # Neither reader has any initialized words. A load would fail.
            r = meter.run([[], []], args)
            assert (r.status, r.sent, r.loads, r.stores) == (0, None, 0, 0)
            if axis != "length":
                assert r.ops <= caps[axis]
    return len(queries)


def check(tmp, prefix, flags, ceiling):
    wasm = tmp / (prefix + ".wasm")
    built = invoke("compile", CLIENT, wasm, *flags)
    assert built == invoke("certify", CLIENT, wasm, *flags)
    assert wasm.read_bytes() == image("BookingBytes", prefix + "Bytes")
    bill = report(built)
    assert bill["pages"] == 1 and bill["ops"] == ceiling
    meter = Module(wasm.read_bytes()) if WABT else None
    count = check_denied(wasm, meter, flags)

    samples, replies = [], []
    for bins, holds, level, payload in [
            ([], [], 0, []), ([7, 1], [], 10, None), ([7, 1, 0, 0, 1, 0], [], 10, None),
            ([1, 0, 0]*24, [], 1, [1, 1]*24), ([7, 1, 0], [7, 7], 10, []),
            ([17, 7, 3, 18, 5, 2], [18], 10, [17, 6]), ([1, 4, 7], [], 10, None)]:
        n, m = len(bins), len(holds)
        budget = grant(n, m)
        for calls, ack in [(0, True), (1, False), (MASK, True)]:
            status = 1 if payload is None else 2 if not calls else 4 if ack else 3
            sent = payload if status >= 3 else None
            spent = int(sent is not None)
            args = [*budget, calls, level]
            samples.append(([bins, holds], args, ack))
            replies.append(dict(status=status, sent=sent, spent=spent, remaining=calls-spent))
            if meter:
                r = meter.run([bins, holds], [n, *budget, calls, m, level], ack, limit=ceiling)
                assert (r.status, r.sent) == (status, sent)
                if calls == MASK:
                    wire = [",".join(map(str, xs)) or "-" for xs in [bins, holds]]
                    trace = invoke("trace", CLIENT, "--wasm", wasm, wire[0], "--reader", wire[1],
                                   *args, *flags)
                    expect(f"ops={r.ops} stack={r.stack} control={r.control}", trace)
    if NODE:
        assert engine(wasm, samples) == replies
    print(f"Matched {prefix} warehouse image with the proof")
    if NODE or WABT:
        print(f"Checked {count} denials and {len(samples)} calls with available engines")


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        check(Path(folder), "fused", (), 7701997)
        check(Path(folder), "separate", REPLACE, 7852415)
