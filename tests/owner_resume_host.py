"""Move actual returned owners across calls with and without spare capacity."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
CASES = "experiments/review/owners/cases.lorlib"

HOST = r"""
import assert from 'node:assert/strict'
import {readFileSync, writeFileSync} from 'node:fs'
import {composeUsage, dense, loadOwner} from './tools/owner.mjs'
import {PublicationError} from './tools/plugin.mjs'

const fixtures = JSON.parse(readFileSync(0, 'utf8'))
function load(key, length, overrides = {}) {
  const {file, source, ...options} = fixtures[key]
  return loadOwner(readFileSync(file), source, {...options, length, ...overrides})
}
const allocate = load('allocate', 1), insert = load('insert', 1)
const sort = load('sort', 3), fresh = load('fresh', 4)
const append = load('append', 4), tail = load('append', 5)
const frame = load('frame', 6), encode = load('encode', 6)
assert(!Object.hasOwn(sort.quote, 'ownerMaxSpare'))
assert.deepEqual([insert, append, frame, encode].map(f => f.quote.ownerMaxSpare), [1,2,0,0])
assert(Object.isFrozen(insert.quote))
for (const resume of [-1, 2**32, null, '1']) {
  assert.throws(() => load('insert', 1, {resume}), /32-bit/)
}

// Preallocation pays for growth once. With three live cells, a fresh
// dense input cannot grow but the returned owner can use its spare.
const xs = allocate(dense([1]), [9,4,1]).owner
const request = Object.freeze([32,3,2,0]), outer = insert.quote.source
assert.equal(xs.capacity, 2)
assert.equal(load('sort', 1)(dense([1]), [100,3,2,0]).offer.tag, 'right')
assert.throws(() => insert(dense([1]), request), /returned/)
assert.throws(() => allocate(xs, [9,4,1]), /compact/)
assert.throws(() => insert(xs, [...request, 0]), /arguments/)
assert.throws(() => append(xs, [100,7,1,2,17]), /lengths differ/)
const noRoom = load('encode', 1)
assert.throws(() => noRoom(dense([1]), [58,7,2,0]), /returned/)
assert.throws(() => noRoom(xs, [58,7,2,0]), /spare/)
let attempts = 0
for (const [logical, grant, status] of [
  [request, {...outer, steps: outer.steps-1}, 0],
  [[31,3,2,0], outer, 1], [[32,2,2,0], outer, 1], [[32,3,1,0], outer, 1],
  [request, {...outer, calls: 0}, 2], [request, {...outer, calls: 2}, 3]
]) {
  const r = insert(xs, logical, grant, offer => {
    attempts++
    assert.deepEqual(offer.data, [0,1])
    return false
  })
  const spent = Number(status === 3)
  assert.equal(r.regrant, undefined)
  assert.deepEqual([r.status,r.owner,r.spent,r.remaining], [status,null,spent,grant.calls-spent])
  assert.deepEqual(xs.read(), [1])
}
assert.equal(attempts, 1)
for (const [publish, cause] of [[() => xs.compact(), /reenter/],
                                [() => append(xs, []), /reenter/],
                                [() => { throw Error('sink') }, /sink/]]) {
  assert.throws(() => insert(xs, request, outer, publish), e =>
    e instanceof PublicationError && e.receipt.spent === 1 && cause.test(e.cause.message))
  assert.deepEqual(xs.read(), [1])
}
const sorted = insert(xs, request)
assert.deepEqual(sorted.sent, [0,1, 1,2,32,0,3,0,2,2])
assert.deepEqual(sorted.owner.read(), [0,1])
assert.throws(() => xs.read(), /moved/)

// The very same resume instance sees either zero or two spare words.
const make = () => sort(dense([1,4,8]), [57,10,2,3]).owner
const start = make(), params = [100,7,1,2,17]
assert.deepEqual([start.length,start.capacity], [4,6])
const compact = start.compact()
assert.throws(() => start.read(), /moved/)
assert.throws(() => append(compact, params), /returned/)
const short = fresh(compact, params)
assert.deepEqual([short.offer.tag,short.owner.capacity], ['right',4])
const still = append(short.owner, params)
assert.deepEqual([still.offer.tag,still.owner.read()], ['right',[1,3,4,8]])
const full = make()
assert.equal(append(full, [11,6,1,2,17]).status, 1)
const done = append(full, [11,7,1,2,17])
assert.deepEqual(done.sent, [1,6,11,0,7,0,1,1,17,17])
assert.deepEqual(done.owner.read(), [1,3,4,8,17,17])
assert.throws(() => full.read(), /moved/)

// One procedure grant spans both commands. Each transport is separate.
const initial = sort(dense([1,4,8]), [68,10,2,3])
assert(Object.isFrozen(initial.regrant))
assert.deepEqual(initial.regrant, [11,10,2])
const last = append(initial.owner, [...initial.regrant, 2,17])
assert.deepEqual(last.regrant, [0,10,2])
const usage = composeUsage(initial.offer.usage, last.offer.usage)
assert.deepEqual(usage, {steps: {peak: 68, refund: 0}, cells: {peak: 10, refund: 3},
                         frames: {peak: 2, refund: 2}})
assert(Object.isFrozen(usage) && Object.isFrozen(usage.steps))
assert.equal(last.owner.capacity+1, usage.cells.peak-usage.cells.refund)
assert.deepEqual(last.owner.read(), [1,3,4,8,17,17])
const low = sort(dense([1,4,8]), [67,10,2,3])
assert.equal(append(low.owner, [...low.regrant, 2,17]).status, 1)
assert.deepEqual(low.owner.read(), [1,3,4,8])
for (const cells of [7,12,13]) {
  const retry = fresh(make().compact(), [100,cells,1,2,17])
  assert.equal(retry.offer.tag, cells >= 13 ? 'left' : 'right')
}

// Keep two suffixes without intervening reads, then retain the entire
// input on rollback and rewrite it with a different certified program.
const first = append(make(), [10,7,1,1,17]).owner
const second = tail(first, [10,7,1,1,23]).owner
assert.throws(() => first.read(), /moved/)
const kept = frame(second, [133,9,2])
assert.deepEqual(kept.sent, [6,6,133,7,9,2,2,2])
assert.deepEqual(kept.offer.data, [1,3,4,8,17,23])
assert(Object.isFrozen(kept.offer.data))
const delta = encode(kept.owner, [58,7,2,0])
assert.deepEqual(delta.owner.read(), [1,2,1,4,9,6])
assert.throws(() => kept.owner.read(), /moved/)

// A stale checker response must fail even when the rest of the quote
// and the binary match the request exactly.
process.env.LORENZ = process.argv[1]
for (const [key, run, ownerMaxSpare] of [
  ['insert',insert,undefined], ['insert',insert,0], ['insert',insert,'1'], ['allocate',allocate,0]
]) {
  const q = {...run.quote, ownerMaxSpare}
  writeFileSync(process.env.LORENZ, '#!/usr/bin/env node\nprocess.stdout.write(' +
    JSON.stringify(JSON.stringify(q)) + ')\n', {mode: 0o700})
  assert.throws(() => load(key, 1), /resume certificate/)
}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lorenz", type=Path, default=ROOT / ".lake/build/bin/lorenz")
    cli = parser.parse_args().lorenz.resolve()
    node = shutil.which("node")
    if not node:
        print("Skipping owner resume host checks because Node is unavailable")
        return
    with TemporaryDirectory() as folder:
        fixtures = {}
        for key, name, spare in [
                ("allocate", "preallocate", None), ("sort", "insort_right", None),
                ("insert", "insort_right", 1), ("fresh", "appendSamples", None),
                ("append", "appendSamples", 2), ("frame", "frame", 0), ("encode", "encodeFrom", 0)]:
            source = "examples/log/direct.lorlib" if name == "appendSamples" else CASES
            file = str(Path(folder) / (key + ".wasm"))
            entry = dict(source=source, file=file, name=name, upto=16)
            args = [source, file, "--owner", name, "--upto", "16"]
            if spare is not None:
                entry["resume"] = spare
                args.extend(["--resume", str(spare)])
            subprocess.run([cli, "compile", *args], cwd=ROOT, stdout=subprocess.DEVNULL,
                           check=True, timeout=15)
            fixtures[key] = entry
        subprocess.run([node, "--input-type=module", "-e", HOST, Path(folder) / "replay"],
                       input=json.dumps(fixtures), cwd=ROOT, text=True, check=True, timeout=30,
                       env=dict(os.environ, LORENZ=str(cli)))
    print("Checked owner capacity, repeated appends, rewrites and refusals across resume calls")


if __name__ == "__main__":
    main()
