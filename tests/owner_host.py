"""Exercise fresh owner handles and replay each return at its measured logical peaks."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
LIMIT = 4096

HOST = r"""
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {dense, loadOwner} from './tools/owner.mjs'
import {load as unchecked, loadCertified, PublicationError} from './tools/plugin.mjs'

const fixtures = JSON.parse(readFileSync(0, 'utf8'))
function load(key, length = 1) {
  const {file, source, name, upto, quote} = fixtures[key]
  const bytes = readFileSync(file)
  const run = loadOwner(bytes, source, {name, upto, length})
  bytes.fill(0)
  assert.equal(run.quote.ownerABI, 'append-v1')
  if (length === 1) assert.deepEqual(run.quote, quote)
  return run
}
const direct = load('direct'), buffered = load('buffered')
const allocate = load('preallocate'), pair = load('appendPair')
const moved = owner => assert.throws(() => owner.read(), /moved/)
const sample = 0xffffffff
const values = [4, sample]

// The same client and exact grants can produce different committed arms.
function replay(run, space, words, tag, capacity, suffix, gates) {
  const original = [1]
  const input = dense(original)
  original[0] = 99
  input.read()[0] = 42
  const reply = run(input, [100, space, 2, ...words])
  assert.deepEqual([reply.status, reply.spent, reply.remaining], [4, 1, 0])
  moved(input)
  assert.throws(() => run(input, [100, space, 2, ...words]), /moved/)
  assert.equal(reply.offer.tag, tag)
  assert.equal(reply.owner.length, 1 + suffix.length)
  assert.equal(reply.owner.capacity, capacity)
  assert.deepEqual(reply.owner.read(), [1, ...suffix])
  const usage = ['steps','cells','frames'].map(k => reply.offer.usage[k])
  assert.deepEqual(usage.flatMap(g => [g.peak, g.refund]), gates)
  const exact = [...usage.map(g => g.peak), ...words]
  const again = run(dense([1]), exact, run.quote.source)
  assert.deepEqual(again.sent, reply.sent)
  assert.deepEqual(again.owner.read(), reply.owner.read())
  return reply.owner
}
replay(direct, 7, values, 'left', 5, Array(4).fill(sample), [18,0,7,1,1,1])
replay(buffered, 7, values, 'right', 1, [], [15,0,3,1,1,1])
replay(buffered, 8, values, 'left', 5, Array(4).fill(sample), [21,0,8,2,1,1])
const spare = replay(allocate, 4, [], 'array', 2, [], [9,1,4,1,1,1])
const partial = replay(pair, 4, [11,17], 'right', 2, [11], [20,2,4,1,2,2])
replay(pair, 7, [11,17], 'left', 4, [11,17], [22,0,7,2,2,2])

const request = [18,7,1,...values], outer = direct.quote.source
// The checker explicitly certifies that only the prefix length is needed.
const {file, source, name, upto} = fixtures.direct
const bytes = readFileSync(file)
const guarded = new Proxy([1], { get(xs, key) {
  if (key === 'length') return xs.length
  throw Error('read prefix')
} })
const args = [outer.steps, outer.cells, outer.frames, outer.calls, ...request]
const checked = loadCertified(bytes, source, [1], ['--owner', name, '--upto', String(upto)])
assert.equal(checked(guarded, args).status, 4)
assert.throws(() => unchecked(bytes)(guarded, args), /read prefix/)

assert.throws(() => direct(spare, request), /compact/)
const fresh = spare.compact()
moved(spare)
assert.equal(fresh.capacity, 1)
assert.equal(direct(fresh, request).offer.tag, 'left')
const next = load('direct', 2)
assert.throws(() => next(partial, request), /compact/)
assert.deepEqual(next(partial.compact(), [100,12,2,1,17]).owner.read(), [1,11,17])
moved(partial)

// Nothing short of acceptance transfers the input handle.
const xs = dense(new Uint32Array([1]))
let attempts = 0
function denied(status, logical, grant) {
  const r = direct(xs, logical, grant, () => { attempts++; return true })
  assert.deepEqual(r, {status, spent: 0, remaining: grant.calls, sent: null,
                       offer: null, owner: null})
  assert.deepEqual(xs.read(), [1])
}
for (const key of ['steps','cells','frames'])
  denied(0, request, {...outer, [key]: outer[key]-1})
for (const limits of [[17,7,1],[18,0,1],[18,7,0]]) denied(1, [...limits, ...values], outer)
denied(2, request, {...outer, calls: 0})
assert.equal(attempts, 0)
const refused = direct(xs, request, {...outer, calls: 2}, offer => {
  attempts++
  assert(Object.isFrozen(offer.usage) && Object.isFrozen(offer.suffix))
  assert.deepEqual(offer.suffix, Array(4).fill(sample))
  return false
})
assert.equal(attempts, 1)
assert.deepEqual([refused.status, refused.spent, refused.remaining, refused.owner], [3,1,1,null])
assert.deepEqual(xs.read(), [1])

// A callback error carries one debit. Even another guest cannot move a busy input.
for (const [publish, cause] of [[() => { throw Error('sink') }, /sink/],
                                [() => Promise.resolve(true), /synchronous Boolean/],
                                [() => buffered(xs, request), /reenter/],
                                [() => direct(dense([1]), request), /reenter/],
                                [() => xs.compact(), /reenter/]]) {
  assert.throws(() => direct(xs, request, outer, publish), e =>
    e instanceof PublicationError && e.receipt.spent === 1 && e.receipt.remaining === 0 &&
    cause.test(e.cause.message))
  assert.deepEqual(xs.read(), [1])
}
const nested = request.slice()
Object.defineProperty(nested, 0, {get() { return direct(dense([1]), request) }})
assert.throws(() => direct(xs, nested), /reenter/)
assert.throws(() => dense([2**32]), /32-bit/)
assert.throws(() => direct(xs, [...request, 2]), /arguments/)
assert.throws(() => direct(xs, [18,7,1,4,-1]), /32-bit/)
assert.throws(() => direct(dense([]), request), /lengths differ/)
assert.deepEqual(direct(xs, request).owner.read(), [1, ...Array(4).fill(sample)])
moved(xs)
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lorenz", type=Path, default=ROOT / ".lake/build/bin/lorenz")
    cli = parser.parse_args().lorenz.resolve()
    node = shutil.which("node")
    if not node:
        print("Skipping owner host checks because Node is unavailable")
        return
    with TemporaryDirectory() as folder:
        fixtures = {}
        for key in ("direct", "buffered", "preallocate", "appendPair"):
            log = key in ("direct", "buffered")
            src = f"examples/log/{key}.lorlib" if log else "experiments/review/owners/cases.lorlib"
            name = "appendSamples" if log else key
            wasm = str(Path(folder) / (key + ".wasm"))
            args = [src, wasm, "--owner", name, "--upto", str(LIMIT)]
            subprocess.run([cli, "compile", *args], cwd=ROOT, check=True, timeout=15,
                           stdout=subprocess.DEVNULL)
            quote = subprocess.check_output([cli, "certify", *args, "--lengths", "1",
                                             "--quote-json"], cwd=ROOT, timeout=15)
            fixtures[key] = dict(source=src, file=wasm, name=name, upto=LIMIT, quote=json.loads(quote))
        subprocess.run([node, "--input-type=module", "-e", HOST], input=json.dumps(fixtures),
                       cwd=ROOT, text=True, check=True, timeout=30,
                       env=dict(os.environ, LORENZ=str(cli)))
    print("Checked both owner providers, measured grants, moves and publication failures")


if __name__ == "__main__":
    main()
