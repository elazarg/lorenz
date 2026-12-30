"""Check lookup prices on both sides of a width cutoff and before any input read."""
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from plugin_meter import Module
from plugins import NODE, WABT
from source import ROOT, invoke

COPY = """stream take(mut array out, array xs, word count) returns word budget steps 11*n + 13 width n {
  for x in xs limit min(count, 16) { emit out x; }
  return 1;
}
stream copy(mut array out, array xs) returns word steps infer {
  for x in xs { emit out x; }
  return 1;
}
plugin take upto 16 width <= arg(0)
  lookup prices stride STRIDE key 0 into 0 upto LIMIT
  then copy publish with quota(Calls);
"""

HOST = r"""
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {load} from './tools/plugin.mjs'

const run = load(readFileSync(process.argv[1]))
const {rows, malformed} = JSON.parse(readFileSync(0, 'utf8'))
for (const [xs, args, sent] of rows) {
  const trap = {length:xs.length, get 0() { assert.fail('read before admission') }}
  const short = [args[0]-1, ...args.slice(1)]
  const denied = run(trap, short, {prices:assert.fail, publish:assert.fail})
  assert.deepEqual([denied.status,denied.spent], [0,0])
  const r = run(xs, args, {prices:k => k+100, publish:() => true})
  assert.deepEqual([r.status,r.sent,r.spent], sent ? [4,sent,args[3]] : [1,null,0])
}
for (const file of malformed) {
  const bytes = readFileSync(file)
  assert(WebAssembly.validate(bytes))
  assert.throws(() => load(bytes), /unexpected Lorenz plugin header/)
}
"""


def mutations(path, stride):
    # Alter only the admission divisor. The record loop still uses its
    # original stride. All mutations preserve the WebAssembly stack type.
    if stride == 3:
        old = "41 03"
        replacements = ["41 00", "41 7f", "20 00", "41 02"]  # zero, -1, reader length, another legal stride
    elif stride == 2**30:
        old = "41 80 80 80 80 04"
        replacements = ["41 81 80 80 80 04"]
    else:
        return
    raw = path.read_bytes()
    pattern = bytes.fromhex(old + " 6e")
    assert raw.count(pattern) >= 2  # price first, record validation second
    for i, new in enumerate(replacements):
        changed = raw.replace(pattern, bytes.fromhex(new + " 6e"), 1)
        file = path.with_suffix(f".bad{i}.wasm")
        file.write_bytes(changed)
        if WABT:
            try:
                Module(changed)
            except ValueError as error:
                assert "price divisor" in str(error)
            else:
                raise AssertionError("invalid divisor accepted")
        yield str(file)


def exercise(tmp, stride, limit, sizes, *options):
    src = tmp / f"copy-{stride}-{limit}-{len(options)}.lor"
    src.write_text(COPY.replace("STRIDE", str(stride)).replace("LIMIT", str(limit)))
    wasm = src.with_suffix(".wasm")
    invoke("compile", src, wasm, *options)
    meter = Module(wasm.read_bytes()) if WABT else None
    rows = []
    for n, requested in sizes:
        width = min(n, requested)
        count = min(limit, width // stride)
        # Charge both passes, the six-step boundary and one shape
        # check. Only complete records up to the limit add four each.
        steps = (11*n + 13) + (3*width + 3) + 6 + 1 + 4*count
        args = [steps, n + 2*width, 1, count + 1, requested]
        quote = json.loads(invoke("certify", src, wasm, "--lengths", n, "--words", requested,
                                  "--quote-json"))
        assert quote["source"] == dict(zip(("steps", "cells", "frames", "calls"), args[:4]))
        xs = list(range(n))
        sent = xs[:width] if width == stride*count else None
        if sent is not None:
            for i in range(0, width, stride):
                sent[i] = xs[i] + 100
        rows.append((xs, args, sent))
        if meter:
            guest = quote["guest"]
            short = [n, args[0]-1, *args[1:]]
            denied = meter.run(xs, short, limit=guest["denialOps"]["steps"])
            assert (denied.status, denied.loads, denied.stores) == (0, 0, 0)
            result = meter.run(xs, [n, *args], lookup=lambda k: k+100, limit=guest["ops"])
            assert (result.status, result.sent) == (4 if sent is not None else 1, sent)
    bad = list(mutations(wasm, stride)) if limit and not options else []
    if NODE:
        subprocess.run([NODE, "--input-type=module", "-e", HOST, wasm], cwd=ROOT, check=True,
                       input=json.dumps(dict(rows=rows, malformed=bad)), text=True, timeout=10)


def wide_repeat(tmp):
    # The stage can use the full u32 range for rows, even though the
    # lookup between stages must use the stride of the actual records.
    src = tmp / "wide.lor"
    src.write_text("""stream take(mut array out, array xs) returns word steps infer {
  emit out 1; emit out 2; emit out 3;
  repeat len(xs) / 4294967295 { emit out 0; }
  return 1;
}
stream copy(mut array out, array xs) returns word steps infer {
  for x in xs { emit out x; }
  return 1;
}
plugin take upto 16 lookup prices stride 3 key 0 into 0 upto 2
  then copy publish with quota(Calls);
""")
    xs, args, sent = list(range(7)), [32, 13, 1, 2], [101, 2, 3]
    for mode in ([], ["--baseline"]):
        wasm = tmp / ("wide-baseline.wasm" if mode else "wide.wasm")
        invoke("compile", src, wasm, *mode)
        if WABT:
            result = Module(wasm.read_bytes()).run(xs, [len(xs), *args], lookup=lambda k: k+100)
            assert (result.status, result.sent) == (4, sent)
        if NODE:
            subprocess.run([NODE, "--input-type=module", "-e", HOST, wasm], cwd=ROOT, check=True,
                           input=json.dumps(dict(rows=[[xs, args, sent]], malformed=[])), text=True, timeout=10)


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        root = Path(folder)
        wide_repeat(root)
        exercise(root, 3, 2, [(9, w) for w in (0, 2, 3, 5, 6, 7, 9)] + [(3, 12)])
        exercise(root, 3, 2, [(6, 5), (6, 6)], "--baseline")
        exercise(root, 3, 0, [(0, 0), (3, 3)])
        exercise(root, 1, 1, [(2, 0), (2, 1), (2, 2)])
        # A wrapped cutoff of four would charge the full limit even
        # for a four-word request that cannot contain a single record.
        exercise(root, 5, (2**32 + 4)//5, [(10, 4), (10, 5), (10, 10)])
        exercise(root, 2**30, 4, [(16, 0), (16, 16)])
    print("Checked lookup admission cutoffs, exact grants and literal divisors")
