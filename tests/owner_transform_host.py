"""Check owner scans, movement on acceptance and restaging across return formats."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]

HOST = r"""
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {dense, loadOwner} from './tools/owner.mjs'
import {loadCertified, PublicationError} from './tools/plugin.mjs'

const fixtures = JSON.parse(readFileSync(0, 'utf8'))
function load(name, length) {
  const {file, source, upto} = fixtures[name]
  return loadOwner(readFileSync(file), source, {name, length, upto})
}
const encode = load('encodeFrom', 3), insert = load('insort_right', 3)
const append = load('appendSamples', 4)
assert.equal(encode.quote.ownerABI, 'rewrite-v1')
assert.equal(insert.quote.ownerABI, 'rewrite-v1')
assert.equal(append.quote.ownerABI, 'append-v1')

function accepted(run, input, request, data, tag, capacity, gates) {
  const r = run(input, request)
  assert.deepEqual([r.status, r.spent, r.remaining], [4,1,0])
  assert.throws(() => input.read(), /moved/)
  assert.equal('suffix' in r.offer, false)
  assert(Object.isFrozen(r.offer.data))
  assert.deepEqual([r.offer.data, r.offer.tag, r.offer.capacity], [data, tag, capacity])
  assert.deepEqual([r.owner.read(), r.owner.length, r.owner.capacity], [data, data.length, capacity])
  const usage = ['steps','cells','frames'].map(k => r.offer.usage[k])
  assert.deepEqual(usage.flatMap(g => [g.peak, g.refund]), gates)
  assert.deepEqual(r.sent, [...data, ['array','left','right'].indexOf(tag), capacity, ...gates])
  return r.owner
}

// Hold lengths, grants and parameter fixed while changing the entire prefix.
const mask = 0xffffffff, deltas = [37,4,2,1]
accepted(encode, dense([3,5,9]), deltas, [2,2,4], 'array', 3, [37,0,4,0,2,2])
accepted(encode, dense([0,mask,0]), deltas, [mask,mask,1], 'array', 3, [37,0,4,0,2,2])
accepted(load('encodeFrom', 0), dense([]), [7,1,2,0], [], 'array', 0, [7,0,1,0,2,2])

const {file, source, upto} = fixtures.encodeFrom
const flags = ['--owner','encodeFrom','--upto',String(upto)]
const raw = loadCertified(readFileSync(file), source, [3], flags)
let reads = 0
const staged = new Proxy([3,5,9], { get(xs, key) {
  if (key !== 'length') reads++
  return xs[key]
} })
const {steps, cells, frames} = raw.quote.source
assert.equal(raw(staged, [steps-1,cells,frames,1,...deltas]).status, 0)
assert.equal(reads, 0)
assert.equal(raw(staged, [steps,cells,frames,1,...deltas]).status, 4)
assert.equal(reads, 3)

// A paid right arm returns the original contents in a new handle.
const xs = [1,4,8], changed = [1,3,4,8], request = [57,10,2,3]
const right = accepted(insert, dense(xs), [13,9,1,3], xs, 'right', 3, [13,4,4,0,1,1])
assert.throws(() => insert(right, request), /compact/)
const input = right.compact()
assert.throws(() => right.read(), /moved/)
const grant = insert.quote.source
let calls = 0
const refuse = offer => { calls++; assert.deepEqual(offer.data, changed); return false }
for (const [args, funds, status] of [
  [[56,10,2,3], grant, 1], [request, {...grant, steps: grant.steps-1}, 0],
  [request, {...grant, calls: 0}, 2], [request, {...grant, calls: 2}, 3]
]) {
  const r = insert(input, args, funds, refuse)
  const spent = Number(status === 3)
  assert.deepEqual([r.status,r.spent,r.remaining,r.owner], [status,spent,funds.calls-spent,null])
  assert.deepEqual(input.read(), xs)
}
assert.equal(calls, 1)
assert.throws(() => insert(input, request, grant, () => { throw Error('sink') }),
  e => e instanceof PublicationError && e.receipt.spent === 1 && e.cause.message === 'sink')
assert.deepEqual(input.read(), xs)

const sorted = accepted(insert, input, request, changed, 'left', 6, [57,0,10,3,2,2])
accepted(insert, dense([1,1,9]), [51,10,2,1], [1,1,1,9], 'left', 6, [51,0,10,3,2,2])
assert.deepEqual(sorted.read(), changed)
assert.throws(() => append(sorted, [100,20,2,2,17]), /compact/)
const fresh = sorted.compact()
assert.equal(fresh.capacity, 4)
const done = append(fresh, [100,20,2,2,17])
assert.equal(done.status, 4)
assert.equal('data' in done.offer, false)
assert.deepEqual(done.offer.suffix, [17,17])
assert.deepEqual(done.owner.read(), [...changed,17,17])
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lorenz", type=Path, default=ROOT / ".lake/build/bin/lorenz")
    cli = parser.parse_args().lorenz.resolve()
    node = shutil.which("node")
    if not node:
        print("Skipping owner transform host checks because Node is unavailable")
        return
    with TemporaryDirectory() as folder:
        fixtures = {}
        for name in ("encodeFrom", "insort_right", "appendSamples"):
            src = ("examples/log/direct.lorlib" if name == "appendSamples"
                   else "experiments/review/owners/cases.lorlib")
            wasm = str(Path(folder) / (name + ".wasm"))
            subprocess.run([cli, "compile", src, wasm, "--owner", name, "--upto", "16"],
                           cwd=ROOT, stdout=subprocess.DEVNULL, check=True, timeout=15)
            fixtures[name] = dict(source=src, file=wasm, upto=16)
        subprocess.run([node, "--input-type=module", "-e", HOST], input=json.dumps(fixtures),
                       cwd=ROOT, text=True, check=True, timeout=30,
                       env=dict(os.environ, LORENZ=str(cli)))
    print("Checked owner rewrites, prefix staging and compaction before append")


if __name__ == "__main__":
    main()
