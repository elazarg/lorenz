// LORENZ=./lorenz node experiments/review/batch/slots.mjs
import assert from 'node:assert/strict'
import {policyPrice} from './driver.mjs'
import {installBatch, openFunded, planBatch, quoteBatch} from './budget.mjs'

assert.deepEqual(installBatch({slots:true}), ['rows','fast','original','slots'])
const previous = process.env.LORENZ
process.env.LORENZ = 'unavailable-after-installation'
try {
  // Compare the installed tables with the proved price difference
  // (Proofs/BatchSlots.lean), including the decoder-only region.
  for (let b = 0; b <= 13104; b++) {
    const d = (b * 137) % 4097
    const expected = quoteBatch(b,d,'rows')
    if (b <= 2560) {
      const groups = Math.min(256, Math.floor(b/2))
      expected.source.steps += 13*groups
      expected.guestOps += 14*groups + 8
    }
    assert.deepEqual(quoteBatch(b,d,'slots'), expected)
  }
  assert.deepEqual(quoteBatch(12,3,'slots'), {
    source:{steps:2512, cells:48, frames:1}, owner:{steps:162, cells:44, frames:2},
    calls:9, guestOps:4893
  })
  assert.equal(policyPrice('rows',6).source.steps, 577)
  assert.equal(policyPrice('slots',6).source.steps, 616)
  assert.throws(() => quoteBatch(13105,0,'slots'), RangeError)
  assert.throws(() => quoteBatch(4,4097,'slots'), RangeError)

  const limits = new Map([[0,1000],[1,1000],[2,1000]])
  for (const last of [1,2]) {
    const bytes = Array.from({length:256}, (_, i) => [i === 255 ? last : i % 2, 1]).flat()
    const quote = quoteBatch(bytes.length,0,'slots')
    // Greater ceilings cannot win the planner's ceiling minimization.
    assert.equal(planBatch(bytes.length,0,quote).provider, 'rows')
    const worker = openFunded([], 'slots')
    const hidden = {bytes:{length:bytes.length, get 0() { assert.fail('read before admission') }}}
    for (const short of [{guestOps:quote.guestOps-1},
                         {source:{...quote.source, steps:quote.source.steps-1}}]) {
      const r = worker.run(hidden, {...quote, ...short}, assert.fail)
      assert.equal(r.reason, 'unfunded')
      assert.equal(r.spent, 0)
    }
    const expected = last === 1 ? [0,128,872,1,128,872] : [0,128,872,1,127,873,2,1,999]
    for (const accept of [false,true]) {
      let offers = 0
      const r = worker.run({bytes, control:256, limits}, quote, report => {
        offers++
        assert.deepEqual(report, expected)
        return accept
      })
      assert.equal(offers,1)
      assert.equal(r.reason,accept ? 'accepted' : 'refused')
      assert.equal(r.spent,expected.length/3 + 3)
      assert.deepEqual(worker.read(), accept ? expected : [])
    }
  }
  console.log('Checked 13,105 two-slot prices, refusals before spending and a late third payee')
} finally {
  if (previous === undefined) delete process.env.LORENZ
  else process.env.LORENZ = previous
}
