// Deploy under different target limits, then submit the same binary batch.
import assert from 'node:assert/strict'
import {openBatch, selectPolicy} from './driver.mjs'
import {openFunded, quoteBatch, planBatch} from './budget.mjs'

const compact = selectPolicy({control:7})
const fast = selectPolicy({ops:8000000, control:8})
const rows = selectPolicy({ops:3400000})
assert.equal(rows, 'rows')
assert.equal(selectPolicy(), rows)
assert.equal(compact, 'original')
assert.equal(fast, 'fast')
assert.equal(selectPolicy({bytes:881}), compact)
assert.equal(selectPolicy({ops:8000000, control:7}), null)
assert.equal(selectPolicy({ops:7935380, stack:6, locals:27, pages:1, control:8, bytes:894}), fast)
assert.equal(selectPolicy({ops:7935379, control:8}), null)
assert.equal(selectPolicy({ops:3396780, stack:6, locals:32, pages:1, control:11, bytes:1043}), rows)
assert.equal(selectPolicy({ops:3396779}), null)
assert.equal(selectPolicy({ops:3396780, locals:31}), null)
assert.equal(selectPolicy({ops:3396780, bytes:1042}), null)
assert.throws(() => selectPolicy({steps:0}), RangeError)

const prior = [777,1,0]
const sample = {bytes:Buffer.from('f503c413dd05b009f503bc05', 'hex'),
  control:4400, limits:new Map([[501,3500],[733,1200]])}
const before = openFunded(prior, compact), after = openFunded(prior, fast)
const high = before.quote(sample.bytes.length), low = after.quote(sample.bytes.length)
assert.deepEqual(low, {
  ...high, source:{...high.source, steps:3262}, guestOps:7713
})
const original = before.run(sample, high)
const replaced = after.run(sample, low)
const observation = ({stages, quote, reserved, ...receipt}) => receipt
assert.deepEqual(observation(replaced), observation(original))
assert.deepEqual(after.read(), before.read())
assert.equal(original.reason, 'accepted')
assert.equal(original.spent, 5)
assert.equal(original.reserved.source.steps - replaced.reserved.source.steps, 8*6*6)
assert.equal(original.reserved.guestOps - replaced.reserved.guestOps, 4*6*6)

const grouped = openFunded(prior, rows)
const least = grouped.quote(sample.bytes.length)
assert.deepEqual(least, {
  ...high, source:{steps:2434, cells:48, frames:1}, guestOps:4801
})
const third = grouped.run(sample, least)
assert.deepEqual(observation(third), observation(original))
assert.deepEqual(grouped.read(), before.read())
assert.deepEqual(third.reserved, {source:{steps:1282, cells:24, frames:1}, guestOps:2512})
assert.equal(grouped.quote(2560).guestOps, 3563335)

// A grant can cover the new entry and miss the old one. Both still
// charge the internal transfer from the decoder exactly once.
const run = (provider, steps, cells = 30) => openBatch(prior, null, provider).run({
  ...sample, calls:5, caps:{allowance:{steps,cells}}
})
assert.equal(run(compact, 813).reason, 'denied')
assert.equal(run(fast, 812).spent, 1)
assert.equal(run(fast, 813).reason, 'accepted')
assert.deepEqual(observation(run(fast, 813)), observation(run(compact, 1101)))

assert.equal(run(rows, 576, 24).reason, 'denied')
assert.equal(run(rows, 577, 23).spent, 1)
assert.deepEqual(observation(run(rows, 577, 24)), observation(run(compact, 1101)))

for (const b of [0,1,2,3,12,255,256,511,512,513,2560,2561,13104]) {
  const old = quoteBatch(b, prior.length, compact)
  const next = quoteBatch(b, prior.length, fast)
  const n = b > 2560 ? 0 : Math.min(b, 512)
  assert.deepEqual(next, {...old, source:{...old.source, steps:old.source.steps-8*n*n},
    guestOps:old.guestOps-4*n*n})
}
// At zero decoded words the shape checks cost more, even though the
// source reservation is smaller. Compare every reachable length.
for (let b = 0; b <= 2561; ++b) {
  const a = quoteBatch(b, prior.length, fast), c = quoteBatch(b, prior.length, rows)
  assert(c.source.steps <= a.source.steps && c.source.cells <= a.source.cells)
  assert.equal(c.guestOps > a.guestOps, b === 0)
  assert.equal(c.calls, a.calls)
  assert.deepEqual(c.owner, a.owner)
}
// A smaller source price can require a larger guest budget. No single
// image meets the componentwise minimum, even for the empty message.
const empty = quoteBatch(0, 0, rows), other = quoteBatch(0, 0, fast)
assert.deepEqual([empty.source.steps, empty.guestOps, other.source.steps, other.guestOps],
  [220,583,224,559])
assert.deepEqual(planBatch(0, 0, empty), {provider:rows, quote:empty})
assert.deepEqual(planBatch(0, 0, other), {provider:fast, quote:other})
assert.equal(planBatch(0, 0, {...empty, guestOps:other.guestOps}), null)
assert.equal(planBatch(0, 0, empty, {control:8}), null)
for (const grant of [empty,other]) {
  const plan = planBatch(0, 0, grant)
  const worker = openFunded([], plan.provider)
  const r = worker.run({bytes:[], control:0, limits:new Map()}, grant)
  assert.equal(r.reason, 'accepted')
  assert.equal(r.spent, 3)
  assert.deepEqual(worker.read(), [])
}
assert.deepEqual(planBatch(12, prior.length, high), {provider:rows, quote:least})
assert.deepEqual(planBatch(12, prior.length, high, {control:7}), {provider:compact, quote:high})
assert.equal(planBatch(12, prior.length, least, {control:8}), null)
console.log(JSON.stringify({compact, fast, rows, high, low, least, audit:after.read()}))
