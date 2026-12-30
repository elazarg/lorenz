// LORENZ=./lorenz node experiments/review/batch/installed.mjs
import assert from 'node:assert/strict'
import {snapshotLimits} from './driver.mjs'
import {installBatch, openFunded, planBatch} from './budget.mjs'

function encode(words) {
  const wire = []
  for (let word of words) {
    while (word >= 128) {
      wire.push((word & 127) | 128)
      word >>>= 7
    }
    wire.push(word)
  }
  return wire
}

const policies = installBatch()
assert.deepEqual(policies, ['rows','fast','original'])
const keys = Array.from({length:4096}, (_, i) => Math.imul(2654435761, i) >>> 0)
const limits = new Map(keys.map(k => [k, 100000]))
const snapshot = snapshotLimits(limits)
assert.equal(snapshot.size, keys.length)
assert.throws(() => snapshotLimits([[0,-1]]), TypeError)
limits.clear()
const prior = [99]
const ample = {source:{steps:6000000, cells:30000, frames:1},
  owner:{steps:200000, cells:30000, frames:2}, calls:300, guestOps:12000000}
const targets = [{}, {control:8}, {control:7}]

// An unavailable checker would make the first unexpected call fail.
// Include selection, fresh workers and lengths unknown at installation.
const previous = process.env.LORENZ
process.env.LORENZ = 'unavailable-after-installation'
try {
  const lengths = new Set(), selected = new Set()
  let attempts = 0
  for (let n = 0; n <= 256; ++n) {
    const totals = new Map(), words = []
    let control = 0
    for (let i = 0; i < n; ++i) {
      const k = keys[(17*n + i % (n % 2 ? 5 : 256)) % keys.length]
      const v = 1 + (i + n) % 127
      words.push(k, v)
      totals.set(k, (totals.get(k) ?? 0) + v)
      control += v
    }
    const request = {bytes:encode(words), control, limits:snapshot}
    const {length} = request.bytes
    lengths.add(length)
    const {provider, quote} = planBatch(length, prior.length, ample, targets[n % 3])
    selected.add(provider)
    const app = openFunded(prior, provider)
    const report = [...totals].flatMap(([k,v]) => [k, v, 100000 - v])
    const short = {...quote, guestOps:quote.guestOps - 1}
    const opaque = {bytes:{length, get 0() { assert.fail('payload before admission') }},
      get limits() { assert.fail('snapshot before admission') }}
    assert.equal(app.run(opaque, short, assert.fail).reason, 'unfunded')
    for (const accept of [false, true]) {
      let offered
      const r = app.run(request, quote, xs => { attempts++; offered = xs; return accept })
      assert.deepEqual(offered, report)
      assert.equal(r.reason, accept ? 'accepted' : 'refused')
      assert.equal(r.spent, totals.size + 3)
      assert.deepEqual(app.read(), accept ? prior.concat(report) : prior)
    }
  }
  assert.equal(attempts, 514)
  assert.equal(selected.size, 3)
  assert.equal(planBatch(12, 0, ample, {control:7, ops:8000000}), null)
  const worker = openFunded([], 'rows')
  for (const n of [2561, 13104]) {
    const over = {bytes:Array(n).fill(0), control:0, get limits() { assert.fail('unreachable') }}
    assert.equal(worker.run(over, worker.quote(n), assert.fail).reason, 'overflow')
  }
  assert.deepEqual(worker.read(), [])
  console.log('After installation', {policies, lengths:lengths.size, attempts, policyKeys:snapshot.size})
} finally {
  if (previous === undefined) delete process.env.LORENZ
  else process.env.LORENZ = previous
}
