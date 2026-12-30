"""Compare direct fresh calls with staging, resuming and replacing one owner."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
HOST = r"""
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {composeUsage, dense, loadOwner, prepareOwners} from './tools/owner.mjs'
import {PublicationError} from './tools/plugin.mjs'

const src = 'lib/append.lorlib', max = 0xffffffff
const load = (length, resume) => loadOwner(
  readFileSync(process.argv[1] + (resume === undefined ? '/fresh.wasm' : '/resume.wasm')),
  src, {name:'appendAll', length, upto:16, resume})
const direct = load(2), resumed = load(2,3), tail = load(1,3)
const pair = () => [dense([1,4,8]),dense([17,max])]
const moved = h => assert.throws(() => h.read(), /moved/)
const zero = [0,0,0]
function check(r, steps, peak, refund, left) {
  assert.deepEqual(r.usage, {steps:{peak:steps,refund:0}, cells:{peak,refund}, frames:{peak:0,refund:0}})
  assert.deepEqual(r.regrant, left)
  for (const x of [r,r.owners,...r.owners,r.regrant,r.usage,...Object.values(r.usage)]) {
    assert(Object.isFrozen(x))
  }
}

// Empty arrays still carry one live cell and need three steps to stage.
check(prepareOwners([],zero),0,0,0,zero)
const empty = dense([])
for (const short of [[2,1,0],[3,0,0]]) assert.equal(prepareOwners([empty],short), null)
const held = prepareOwners([empty],new Uint32Array([3,1,0]))
check(held,3,1,0,[0,1,0])
moved(empty)
const kept = prepareOwners(held.owners,held.regrant)
check(kept,0,1,0,[0,1,0])
held.owners.forEach(moved)
assert.equal(prepareOwners([],zero,kept.owners), null)
check(prepareOwners([],[1,1,0],kept.owners),1,1,1,[0,1,0])
kept.owners.forEach(moved)

// Splitting the two fresh entries from the procedure preserves the
// whole receipt, including the work refunded on a refused allocation.
for (const space of [7,12,13]) {
  const grant = [100,space,2], baseline = direct(pair(),grant)
  const inputs = pair()
  assert.equal(prepareOwners(inputs,[10,space,2]),null)
  assert.equal(prepareOwners(inputs,[100,6,2]),null)
  const first = prepareOwners(inputs,grant)
  inputs.forEach(moved)
  check(first,11,7,0,[89,space,2])
  assert.throws(() => direct(first.owners,grant),/compact/)
  const fuel = baseline.offer.usage.steps.peak - 11
  assert.equal(resumed(first.owners,[fuel-1,space,2]).status,1)
  const next = resumed(first.owners,first.regrant)
  first.owners.forEach(moved)
  assert.deepEqual(composeUsage(first.usage,next.offer.usage),baseline.offer.usage)
  assert.deepEqual(next.regrant,baseline.regrant)
  for (const k of ['owner','source']) {
    assert.equal(next[k].capacity,baseline[k].capacity)
    assert.deepEqual(next[k].read(),baseline[k].read())
  }
}

// The two owners occupy ten cells. Dropping the old source before
// staging a new one leaves nine. A dense restage loses the spare slot.
const start = prepareOwners(pair(),[54,13,2])
const prior = resumed(start.owners,start.regrant)
const incoming = dense([23]), transfer = [prior.owner,incoming], drop = [prior.source]
for (const short of [[4,10,0],[5,9,0]]) {
  assert.equal(prepareOwners(transfer,short,drop),null)
  assert.deepEqual([prior.owner.capacity,prior.source.capacity,incoming.capacity],[6,2,1])
}
const swap = prepareOwners(transfer,prior.regrant,drop)
check(swap,5,10,1,[15,13,2])
transfer.forEach(moved)
drop.forEach(moved)
const last = tail(swap.owners,swap.regrant)
assert.deepEqual(last.owner.read(),[1,4,8,17,max,23])
assert.deepEqual(last.source.read(),[23])
assert.equal(last.offer.usage.cells.peak,9)
const finish = prepareOwners([],last.regrant,[last.owner,last.source])
check(finish,2,9,9,[0,13,2])
assert.deepEqual([start.usage,prior.offer.usage,swap.usage,last.offer.usage,finish.usage]
  .reduce(composeUsage), {steps:{peak:54,refund:0},cells:{peak:13,refund:13},frames:{peak:2,refund:2}})
const compact = load(1)([dense([1,4,8,17,max]),dense([23])],[100,13,2])
assert.equal(compact.offer.tag,'right')

// Validate every handle and the complete grant even on a zero budget.
const [a,b] = prepareOwners(pair(),[11,7,0]).owners
const fresh = dense([29]), unrelated = dense([31])
for (const [xs,ys] of [[[a,a],[]],[[a],[b,b]],[[a],[a]]]) {
  assert.throws(() => prepareOwners(xs,zero,ys),/distinct/)
}
assert.throws(() => prepareOwners([a],zero,[fresh]),/fresh/)
assert.throws(() => prepareOwners([a,empty],zero),/moved/)
assert.throws(() => prepareOwners([a,Object.create(b)],zero),/invalid/)
for (const bad of [null,[],[1,2],[1,2,3,4],[max+1,0,0],[0,-1,0],[0,0,1.5],[0,0,'1']]) {
  assert.throws(() => prepareOwners([a],bad,[b]),/grant|32-bit/)
}
for (const operation of [() => a.compact(), () => b.read(), () => fresh.compact(),
                         () => prepareOwners([],zero)]) {
  const args = [0,10,2]
  Object.defineProperty(args,0,{get:operation})
  assert.throws(() => prepareOwners([a,fresh],args,[b]),/reenter/)
}
const proxy = new Proxy([a],{getOwnPropertyDescriptor() { return a.compact() }})
assert.throws(() => prepareOwners(proxy,[max,max,max]),/reenter/)
assert.throws(() => resumed([a,b],[100,13,2],undefined,() => prepareOwners([fresh],zero,[b])),
  e => e instanceof PublicationError && e.receipt.spent === 1 && /reenter/.test(e.cause.message))
assert.deepEqual([a.read(),b.read(),fresh.read()],[[1,4,8],[17,max],[29]])

// A getter cannot redirect the move. Large grants retain all 32 bits.
const xs = [fresh,b], ys = [a], funds = [max,max,max]
Object.defineProperty(funds,0,{get() { xs.fill(unrelated); ys.length=0; return max }})
const ordered = prepareOwners(xs,funds,ys)
check(ordered,5,7,2,[max-5,max,max])
assert.deepEqual(ordered.owners.map(h => h.read()),[[29],[17,max]])
assert.deepEqual(unrelated.read(),[31])
for (const h of [a,b,fresh]) moved(h)

// Replacing a small input with a larger one peaks at final occupancy.
// Neither the fresh input's original array nor a prior read is shared.
const [small,old] = ordered.owners
const words = [1,2,3,4,5], large = dense(words)
words.fill(0)
small.read().fill(0)
assert.equal(prepareOwners([small,large],[9,7,1],[old]),null)
const bigger = prepareOwners([small,large],[9,8,1],[old])
check(bigger,9,8,0,[0,8,1])
assert.deepEqual(bigger.owners.map(x => x.read()),[[29],[1,2,3,4,5]])
for (const h of [small,old,large]) moved(h)
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lorenz", type=Path, default=ROOT / ".lake/build/bin/lorenz")
    cli = parser.parse_args().lorenz.resolve()
    node = shutil.which("node")
    if not node:
        print("Skipping owner handoffs because Node is unavailable")
        return
    with TemporaryDirectory() as folder:
        for name, extra in [("fresh", []), ("resume", ["--resume", "3"])]:
            wasm = Path(folder) / (name + ".wasm")
            subprocess.run([cli, "compile", "lib/append.lorlib", wasm, "--owner", "appendAll",
                            "--upto", "16", *extra], cwd=ROOT, check=True,
                           stdout=subprocess.DEVNULL, timeout=15)
        subprocess.run([node, "--input-type=module", "-e", HOST, folder], cwd=ROOT, check=True,
                       env=dict(os.environ, LORENZ=str(cli)), timeout=30)
    print("Checked owner handoff grants, moves, drops, retry and combined usage")


if __name__ == "__main__":
    main()
