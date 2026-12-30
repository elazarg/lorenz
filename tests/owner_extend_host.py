"""Check two-owner moves, retained capacities and private extension arguments."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
APPEND = "lib/append.lorlib"
SELECT = "examples/owners/extend.lorlib"
CASES = "experiments/review/owners/cases.lorlib"

HOST = r"""
import assert from 'node:assert/strict'
import {readFileSync, writeFileSync} from 'node:fs'
import {composeUsage, dense, loadOwner} from './tools/owner.mjs'
import {loadCertified, PublicationError} from './tools/plugin.mjs'

const fixtures = JSON.parse(readFileSync(0,'utf8'))
function load(key, length = 2) {
  const {file, source, ...config} = fixtures[key]
  return loadOwner(readFileSync(file), source, {...config, length})
}
const append = load('append'), resume = load('resume'), zero = load('zero')
const filter = load('filter'), freshFilter = load('freshFilter', 5)
const xs = [1,4,8], ys = [17,0xffffffff]
const fresh = () => [dense(xs),dense(ys)]
const moved = owner => assert.throws(() => owner.read(), /moved/)
const grant = cells => [1000,cells,4]
const outer = append.quote.source
assert.equal(append.quote.ownerABI, 'extend-v1')
assert.equal(append.quote.ownerLimit, 4096)
assert.deepEqual(append.quote.lengths, [2])
assert.deepEqual([append, resume, freshFilter, filter].map(f => f.quote.wordCount), [4,6,5,7])
assert.deepEqual([zero.quote.ownerMaxSpare,resume.quote.ownerMaxSpare], [0,3])
assert(Object.isFrozen(append.quote))

function check(r, tag, cap, suffix, srcCap = 2) {
  assert.deepEqual([r.status,r.spent,r.offer.tag,r.owner.capacity,r.source.capacity], [4,1,tag,cap,srcCap])
  assert(Object.isFrozen(r) && Object.isFrozen(r.offer.suffix) && Object.isFrozen(r.regrant))
  assert(!Object.hasOwn(r.offer,'data'))
  assert.deepEqual(r.offer.suffix, suffix)
  const u = r.offer.usage
  assert.equal(u.cells.peak - u.cells.refund, cap + srcCap + 2)
  const gates = [u.steps,u.cells,u.frames].flatMap(g => [g.peak,g.refund])
  assert.deepEqual(r.sent, [...suffix, ['array','left','right'].indexOf(tag), cap, ...gates])
}

// Both live allocations need seven cells. On growth the new six-word
// allocation must coexist with them. Both arms move the accepted pair.
for (const cells of [7,12]) {
  const pair = fresh()
  const right = append(pair, grant(cells))
  check(right,'right',3,[])
  pair.forEach(moved)
  assert.deepEqual([right.owner.read(),right.source.read()], [xs,ys])
}
const pair = fresh(), [dst,src] = pair
const spare = dense([99])
const left = append(pair, grant(13), outer, offer => {
  pair.fill(spare)
  return true
})
check(left,'left',6,ys)
moved(dst)
moved(src)
assert.deepEqual(spare.read(), [99])
const {steps, cells, frames} = left.offer.usage
assert.equal(cells.peak, 13)
const exact = [steps.peak,cells.peak,frames.peak]
assert.deepEqual(append(fresh(), exact).sent, left.sent)

// Exhaustion and refusals leave both handles accessible. Neither a
// callback nor an argument getter can move a busy owner.
const input = fresh(), [a,b] = input
const unchanged = () => assert.deepEqual([a.read(),b.read()], [xs,ys])
for (const [money, funds, status] of [
  ...['steps','cells','frames'].map(k => [exact, {...outer, [k]:outer[k]-1}, 0]),
  [grant(6), outer, 1], [[steps.peak-1,13,4], outer, 1], [[1000,13,frames.peak-1], outer, 1],
  [exact, {...outer,calls:0}, 2], [exact, {...outer,calls:2}, 3]
]) {
  const r = append(input, money, funds, status === 3 ? () => false : assert.fail)
  const spent = Number(status === 3)
  assert.deepEqual([r.status,r.owner,r.source,r.regrant,r.spent,r.remaining],
                   [status,null,null,undefined,spent,funds.calls-spent])
  assert.deepEqual(r.sent, spent ? left.sent : null)
  unchanged()
}
for (const publish of [() => a.read(), () => b.compact(), () => append(fresh(),exact),
                       () => freshFilter([spare,b],exact), () => { throw Error('sink') }]) {
  assert.throws(() => append(input,exact,outer,publish), e =>
    e instanceof PublicationError && e.receipt.spent === 1 && /reenter|sink/.test(e.cause.message))
  unchanged()
}
const nested = exact.slice()
Object.defineProperty(nested, 0, {get() { return b.compact() }})
assert.throws(() => append(input,nested), /reenter/)
assert.throws(() => append([b,b],exact), /distinct/)
for (const bad of [a,[a],[a,b,spare],[a,dense([])]]) assert.throws(() => append(bad,exact))
assert.throws(() => append([dense(Array(4097).fill(0)),b],exact), /destination length/)
assert.throws(() => append(input,[...exact,3]), /arguments/)
assert.throws(() => resume(input,exact), /returned/)
unchanged()

// Zero spare still permits resumption. Neither input pays staging again.
const right = append(input,grant(12))
const retry = zero([right.owner,right.source],grant(13))
check(retry,'left',6,ys)
assert.equal(retry.offer.usage.steps.peak, steps.peak - (xs.length+3) - (ys.length+3))
moved(right.owner)
moved(right.source)

// Keep two suffixes without a read, then reverse the roles. Only now
// does the guest need to see the entire extended buffer.
const last = filter([left.owner,left.source],[...left.regrant,ys[1]])
check(last,'left',6,[ys[1]])
const usage = composeUsage(left.offer.usage,last.offer.usage)
assert.deepEqual(usage.cells, {peak:13,refund:3})
const swapped = load('resume',6)([last.source,last.owner],grant(18))
const built = [...xs,...ys,ys[1]]
check(swapped,'left',8,built,6)
assert.deepEqual([swapped.owner.read(),swapped.source.read()], [[...ys,...built],built])

// Distinct spare counts matter. Reversing their hidden words would
// change the resulting capacity even though occupancy stays the same.
const allocate = data => load('allocate',data.length)(dense(data),grant(32)).owner
const d = allocate(xs), s = allocate(ys)
assert.deepEqual([d.capacity,s.capacity], [6,4])
assert.throws(() => append([dense(xs),s],exact), /compact/)
assert.throws(() => resume([d,dense(ys)],exact), /returned/)
assert.throws(() => zero([d,retry.source],exact), /spare/)
const tight = append(fresh(),grant(7)).owner
assert.throws(() => zero([tight,s],exact), /spare/)
assert.equal(resume([d,s],grant(11)).status, 1)
const same = resume([d,s],grant(12))
check(same,'left',6,ys,4)
assert.deepEqual([same.owner.read(),same.source.read()], [[...xs,...ys],ys])
moved(d)
moved(s)

// The public threshold comes after the private metadata in both modes.
const readings = [0,1,2,3,ys[1]]
const overflow = freshFilter([dense([]),dense(readings)],[...grant(32),0])
check(overflow,'right',0,[],5)
const selected = load('filter',5)([overflow.owner,overflow.source],[...grant(11),1])
check(selected,'left',4,readings.slice(1),5)
assert.deepEqual(selected.source.read(),readings)
const cache = load('cache')
check(cache(fresh(),[...grant(12),18]),'array',3,[])
check(cache(fresh(),[...grant(13),18]),'array',6,[ys[1]])

// The lower-level host accepts one reader and checks hidden fields
// before asking for any input, even when no transport grant is available.
function raw(key) {
  const {file,source,name,upto,resume} = fixtures[key]
  const flags = ['--owner',name,'--upto',String(upto)]
  if (resume !== undefined) flags.push('--resume',String(resume))
  return loadCertified(readFileSync(file),source,[2],flags)
}
const start = raw('append'), carry = raw('resume')
const trap = {get length() { assert.fail('inspected reader before checking bounds') }}
for (const [run, hidden, message] of [
  [start,[4097],/destination length/], [carry,[0,4097,0],/destination length/],
  [carry,[4,3,0],/spare/], [carry,[0,3,4],/spare/]
]) assert.throws(() => run(trap,[0,0,0,0,...exact,...hidden]),message)
function funds(run) {
  const {steps,cells,frames,calls} = run.quote.source
  return [steps,cells,frames,calls]
}
let reads = 0
const reader = {length:2, get 0() { reads++; return ys[0] }, get 1() { reads++; return ys[1] }}
assert.equal(start(reader,[0,0,0,1,...exact,3]).status,0)
assert.equal(reads,0)
assert.deepEqual(start(reader,[...funds(start),...exact,3]).sent,left.sent)
assert.equal(reads,2)
assert.deepEqual(carry(ys,[...funds(carry),...grant(12),2,3,3]).sent,same.sent)

// Replay a missing or stale length bound with an otherwise valid quote.
const unary = load('allocate')
process.env.LORENZ = fixtures.append.file + '.replay'
for (const [key, quote, ownerLimit] of [
  ['append',append.quote,undefined], ['append',append.quote,4095], ['allocate',unary.quote,4096]
]) {
  const stale = JSON.stringify({...quote, ownerLimit})
  writeFileSync(process.env.LORENZ, '#!/usr/bin/env node\nprocess.stdout.write(' +
    JSON.stringify(stale) + ')\n', {mode:0o700})
  assert.throws(() => load(key), /owner limit certificate/)
}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lorenz", type=Path, default=ROOT / ".lake/build/bin/lorenz")
    cli = parser.parse_args().lorenz.resolve()
    node = shutil.which("node")
    if not node:
        print("Skipping two-owner host checks because Node is unavailable")
        return
    with TemporaryDirectory() as folder:
        fixtures = {}
        for key, source, name, spare in [
                ("append", APPEND, "appendAll", None), ("resume", APPEND, "appendAll", 3),
                ("zero", APPEND, "appendAll", 0), ("freshFilter", SELECT, "filterAppend", None),
                ("filter", SELECT, "filterAppend", 3), ("cache", SELECT, "cacheReadings", None),
                ("allocate", CASES, "preallocate", None)]:
            file = str(Path(folder) / (key + ".wasm"))
            entry = dict(file=file, source=source, name=name, upto=4096)
            args = [source, file, "--owner", name, "--upto", "4096"]
            if spare is not None:
                entry["resume"] = spare
                args.extend(["--resume", str(spare)])
            subprocess.run([cli, "compile", *args], cwd=ROOT, stdout=subprocess.DEVNULL,
                           check=True, timeout=15)
            fixtures[key] = entry
        subprocess.run([node, "--input-type=module", "-e", HOST], input=json.dumps(fixtures),
                       cwd=ROOT, text=True, check=True, timeout=30,
                       env=dict(os.environ, LORENZ=str(cli)))
    print("Checked two-owner moves, exact grants, continued use and private argument bounds")


if __name__ == "__main__":
    main()
