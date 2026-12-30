// Deploy under different target limits, then submit the same binary batch.
import assert from 'node:assert/strict'
import {openBatch, selectPolicy} from './driver.mjs'
import {openFunded, quoteBatch} from './budget.mjs'

const compact = selectPolicy({control:7})
const fast = selectPolicy({ops:8000000})
assert.equal(compact, 'original')
assert.equal(fast, 'fast')
assert.equal(selectPolicy({bytes:881}), compact)
assert.equal(selectPolicy({ops:8000000, control:7}), null)
assert.equal(selectPolicy({ops:7935380, stack:6, locals:27, pages:1, control:8, bytes:894}), fast)
assert.equal(selectPolicy({ops:7935379}), null)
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

// A grant can cover the new entry and miss the old one. Both still
// charge the internal transfer from the decoder exactly once.
const run = (provider, steps) => openBatch(prior, null, provider).run({
  ...sample, calls:5, caps:{allowance:{steps}}
})
assert.equal(run(compact, 813).reason, 'denied')
assert.equal(run(fast, 812).spent, 1)
assert.equal(run(fast, 813).reason, 'accepted')
assert.deepEqual(observation(run(fast, 813)), observation(run(compact, 1101)))

for (const b of [0,1,2,3,12,255,256,511,512,513,2560,2561,13104]) {
  const old = quoteBatch(b, prior.length, compact)
  const next = quoteBatch(b, prior.length, fast)
  const n = b > 2560 ? 0 : Math.min(b, 512)
  assert.deepEqual(next, {...old, source:{...old.source, steps:old.source.steps-8*n*n},
    guestOps:old.guestOps-4*n*n})
}
console.log(JSON.stringify({compact, fast, high, low, audit:after.read()}))
