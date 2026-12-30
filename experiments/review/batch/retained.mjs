// LORENZ=.lake/build/bin/lorenz node experiments/review/batch/retained.mjs
import assert from 'node:assert/strict'
import {execFileSync} from 'node:child_process'
import {mkdtempSync, readFileSync, rmSync} from 'node:fs'
import {tmpdir} from 'node:os'
import {join} from 'node:path'
import {fileURLToPath} from 'node:url'
import {composeUsage, dense, loadOwner, prepareOwners} from '../../../tools/owner.mjs'
import {openBatch} from './driver.mjs'

// Canonical payment bytes, control total and independently expected audit triples.
const limits = new Map([[501,3500], [733,1200], [17,50], [31,150], [99,990]])
const batches = [
  [[245,3,196,19,221,5,176,9,245,3,188,5],4400,[501,3200,300,733,1200,0]],
  [[17,3],3,[17,3,47]],
  [[31,4,31,3],7,[31,7,143]],
  [[31,80,17,5,99,8],93,[31,80,70,17,5,45,99,8,982]],
  [[17,41,99,60],101,[17,41,9,99,60,930]],
  [[99,108],108,[99,108,882]],
  [[17,12,31,60,17,8],80,[17,20,30,31,60,90]],
  [[17,5],5,[17,5,45]]
]
const expected = batches.flatMap(([, , words]) => words)

function compile() {
  const src = fileURLToPath(new URL('../../../lib/append.lorlib', import.meta.url))
  const dir = mkdtempSync(join(tmpdir(), 'lorenz-retained-'))
  const path = join(dir, 'append.wasm'), cache = new Map()
  try {
    execFileSync(process.env.LORENZ || 'lorenz', ['compile', src, path,
      '--owner', 'appendAll', '--upto', '4096', '--resume', '4096'])
    const bytes = readFileSync(path)
    return length => {
      if (!cache.has(length)) cache.set(length, loadOwner(bytes, src,
        {name:'appendAll', upto:4096, resume:4096, length}))
      return cache.get(length)
    }
  } finally { rmSync(dir, {recursive:true, force:true}) }
}

function usage(steps, peak, live, frames = 2, refund = 0) {
  return {steps:{peak:steps, refund}, cells:{peak, refund:peak-live},
    frames:{peak:frames, refund:frames}}
}

// Collect actual reports. The existing service compacts its destination
// and leaves disposal of the report to the host after each accepted call.
const app = openBatch(), reports = []
const compact = {steps:0, peak:0, transportSteps:0, guestOps:0}
const retained = {...compact}
for (const [bytes, control, words] of batches) {
  const d = app.read().length, n = words.length
  const r = app.run({bytes, control, limits, calls:3+n/3}, report => {
    reports.push(report)
    return true
  })
  assert.equal(r.reason, 'accepted')
  assert.equal(r.spent, 3+n/3)
  assert.deepEqual(reports.at(-1), words)
  const size = Math.max(2*d, d+n)
  assert.deepEqual(r.usage, usage(2*d+8*n+12, d+n+2+size, size+n+2))
  compact.steps += r.usage.steps.peak
  compact.peak = Math.max(compact.peak, r.usage.cells.peak)
  compact.transportSteps += r.stages.at(-1).reservedSteps
  compact.guestOps += r.stages.at(-1).reservedOps
}
assert.deepEqual(app.read(), expected)

// One logical grant covers preparing the inputs, all appends and all
// releases. Each Wasm invocation still needs its own transport grant.
const append = compile(), capacities = []
let audit = dense([]), grant = [434,80,2], total = usage(0,0,0,0)
for (const words of reports) {
  const d = audit.length, old = audit.capacity, n = words.length
  const grow = d+n > old ? Math.max(2*old, d+n) : 0
  const size = grow || old, live = size+n+2
  const prepared = prepareOwners([audit, dense(words)], grant)
  assert.deepEqual(prepared.usage, usage(n+3+(d ? 0 : 3), old+n+2, old+n+2, 0))
  const run = append(n)
  retained.transportSteps += run.quote.source.steps
  retained.guestOps += run.quote.guest.ops
  const r = run(prepared.owners, prepared.regrant)
  assert.equal(r.status, 4)
  assert.equal(r.spent, 1)
  assert.deepEqual(r.offer, {tag:'left', capacity:size, suffix:words,
    usage:usage(7*n+6+(grow ? d : 0), old+n+2+grow, live)})
  assert.deepEqual(r.source.read(), words)
  const released = prepareOwners([r.owner], r.regrant, [r.source])
  assert.deepEqual(released.usage, usage(1, live, size+1, 0))
  assert.throws(() => r.source.read(), /moved/)
  total = [prepared.usage, r.offer.usage, released.usage].reduce(composeUsage, total)
  grant = released.regrant
  audit = released.owners[0]
  capacities.push(audit.capacity)
  assert.deepEqual(grant, [434-total.steps.peak,80,2])
}
assert.deepEqual(audit.read(), expected)
assert.deepEqual(capacities, [6,12,12,24,48,48,48,48])
assert.deepEqual(total, usage(434,80,49))
retained.steps = total.steps.peak
retained.peak = total.cells.peak
const savedSteps = compact.steps-retained.steps, savedPeak = compact.peak-retained.peak
assert.deepEqual([savedSteps, savedPeak], [256,33])
console.log({reports:reports.length, words:audit.length, capacities, spare:audit.capacity-audit.length,
  compact, retained, savedSteps, savedPeak})

// Withhold one of 20 cells, accept the right arm to recover both owners,
// then use that cell in a retry. Failed preparations move neither handle.
const prefix = [777,1,0], pair = [dense(prefix), dense(reports[0])]
assert.equal(prepareOwners(pair, [90,10,2]), null)
const start = prepareOwners(pair, [90,20,2])
const run = append(6)
const refused = run(start.owners, [start.regrant[0],19,2])
assert.equal(refused.status, 4)
assert.deepEqual(refused.offer, {tag:'right', capacity:3, suffix:[], usage:usage(32,11,11,2,9)})
assert.deepEqual(refused.owner.read(), prefix)
assert.deepEqual(refused.source.read(), reports[0])
assert.deepEqual(refused.regrant, [52,19,2])
const retry = run([refused.owner, refused.source], [refused.regrant[0],20,2])
assert.equal(retry.status, 4)
assert.deepEqual(retry.offer, {tag:'left', capacity:9, suffix:reports[0], usage:usage(51,20,17)})
assert.equal(prepareOwners([retry.owner], [1,16,2], [retry.source]), null)
const end = prepareOwners([retry.owner], retry.regrant, [retry.source])
assert.deepEqual(end.owners[0].read(), prefix.concat(reports[0]))
assert.deepEqual(end.regrant, [0,20,2])
const bill = [start.usage, refused.offer.usage, retry.offer.usage, end.usage].reduce(composeUsage)
assert.deepEqual(bill, usage(90,20,10))
console.log('Refusal at 19 cells, retry at 20, then source release', bill)
