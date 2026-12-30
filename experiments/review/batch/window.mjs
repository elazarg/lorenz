// From a checkout or a download, set LORENZ to the built executable.
import assert from 'node:assert/strict'
import {installBatch, openFunded, responseOwner} from './budget.mjs'
import {openBatch} from './driver.mjs'

const max = 0xffffffff
const owner = (steps, cells, frames = 2) => ({steps,cells,frames})

// An independent finite search. Stage both arrays and price each
// possible report at the grant under consideration. Do not invert
// any inequality or use the solver's affordability cut-off.
function safe(bytes, audit, fuel, cells) {
  for (let words = 0; words <= 768 && words + audit <= 4096 && words * 2 <= bytes * 3; words += 3) {
    const staging = words + audit + 2
    if (cells < staging) return false
    const extra = words ? Math.max(2 * audit, audit + words) : 0
    const cost = !words ? audit + 12 : staging + extra <= cells
      ? 2 * audit + 8 * words + 12 : 2 * audit + 5 * words + 11
    if (cost > fuel) return false
  }
  return true
}

function exhaustive() {
  let cases = 0
  for (let d = 0; d <= 9; d++) for (let b = 0; b <= 12; b++) {
    for (let fuel = 0; fuel <= 175; fuel++) {
      let best = null
      for (let cells = 0; cells <= 56; cells++) {
        if (safe(b,d,fuel,cells)) best = cells
        const answer = responseOwner(b,d,owner(fuel,cells))
        assert.equal(answer?.cells ?? null, best)
        cases++
      }
    }
  }
  // Largest report, a partial last triple and empty-only appends.
  for (const [b,d] of [[511,0],[512,0],[2560,3328],[2560,3329],[7,4092],[512,4094],[0,4096]]) {
    for (const fuel of [0,4095,4107,4108,8189,8208,8233,12345,20000,max]) {
      let best = null
      for (let cells = d; cells <= 13088; cells++) {
        if (safe(b,d,fuel,cells)) best = cells
        if (cells % 31 === 0 || best === cells && !safe(b,d,fuel,cells+1)) {
          assert.equal(responseOwner(b,d,owner(fuel,cells))?.cells ?? null, best)
          cases++
        }
      }
    }
  }
  assert.deepEqual(responseOwner(2560,4096,owner(max,max,7)), owner(max,max))
  assert.deepEqual(responseOwner(2561,0,owner(0,0,0)), owner(0,0,0))
  assert.equal(responseOwner(0,0,owner(max,max,1)), null)
  for (const args of [[13105,0,owner(1,2)], [0,4097,owner(1,2)],
    [0,0,owner(-1,2)], [2,0,owner(5,max+1)], [1,0,owner(max+1,1)]])
    assert.throws(() => responseOwner(...args), RangeError)
  console.log('Checked', cases, 'owner offers against direct search')
}

const prior = [9,8,7]
const payment = id => ({bytes:[7,30,id,90], limits:new Map([[7,200],[1,100]]), control:120})
const one = [7,120,80], two = [7,30,170,1,90,10]

function demonstrate(provider) {
  const bare = openBatch(prior,null,provider)
  const raw = bare.run({...payment(1), calls:5, owner:[47,20,2]}, assert.fail)
  assert.equal(raw.reason,'owner-denied')
  assert.equal(raw.spent,4)
  assert.deepEqual(bare.read(), prior)
  const app = openFunded(prior,provider)
  const grant = (steps,cells=20) => ({...app.quote(4), owner:owner(steps,cells)})
  // Each booking decision must precede even the first payload read.
  const unseen = {bytes:{length:4, get 0(){assert.fail('read before funding')}},
    get limits(){assert.fail('unexpected snapshot')}, get control(){assert.fail('unexpected control')}}
  const q = grant(47)
  for (const g of [grant(46), grant(66,10), {...q,owner:owner(max,max,1)},
    {...q,calls:4}, {...q,guestOps:q.guestOps-1},
    ...['steps','cells','frames'].map(k => ({...q,source:{...q.source,[k]:q.source[k]-1}}))]) {
    const result = app.respond(unseen, g, assert.fail)
    assert.equal(result.reason,'unfunded')
    assert.equal(result.spent,0)
  }
  assert.equal(app.run(unseen, q, assert.fail).reason,'unfunded')
  const storage = app.respond(payment(1), q, assert.fail)
  assert.equal(storage.reason, 'space')
  assert.equal(storage.tag, 'right')
  assert.equal(storage.spent, 5)
  assert.deepEqual(storage.usage.steps, {peak:47,refund:9})
  assert.equal(storage.withheld, 1)
  assert.deepEqual(storage.quote.owner, owner(47,19))
  assert.deepEqual(q.owner, owner(47,20))
  assert.deepEqual(app.read(), prior)
  const refused = app.respond(payment(7), q, xs => {
    assert.deepEqual(xs,one)
    assert.throws(() => app.run(unseen,q), /reenter/)
    return false
  })
  assert.equal(refused.reason, 'refused')
  assert.equal(refused.tag, 'left')
  assert.equal(refused.spent, 4)
  assert.deepEqual(app.read(), prior)
  const accepted = app.respond(payment(7), q, xs => {
    assert.deepEqual(xs,one)
    return true
  })
  assert.equal(accepted.reason,'accepted')
  assert.equal(accepted.spent,4)
  assert.equal(accepted.withheld,1)
  assert.equal(accepted.usage.steps.peak,42)
  assert.deepEqual(app.read(), prior.concat(one))
  assert.equal(app.respond(unseen,q,assert.fail).reason,'unfunded')
  const other = openFunded(prior,provider)
  const funded = other.respond(payment(1), {...other.quote(4),owner:owner(66,20)})
  assert.equal(funded.reason,'accepted')
  assert.equal(funded.withheld,0)
  assert.equal(funded.spent,5)
  assert.deepEqual(other.read(), prior.concat(two))
  if (provider === 'rows') {
    console.log('steps  offered  granted  payees  result        calls  step refund')
    for (const [steps, ids, result] of [[47,2,raw],[47,2,storage],[47,1,accepted],[66,2,funded]]) {
      console.log(String(steps).padEnd(7), '20      ', String(20-(result.withheld ?? 0)).padEnd(8),
        String(ids).padEnd(7), result.reason.padEnd(13), String(result.spent).padEnd(6),
        result.usage?.steps.refund ?? '-')
    }
  }
}

const providers = installBatch({slots:true})
process.env.LORENZ = 'unavailable-after-installation'
for (const provider of providers) demonstrate(provider)
exhaustive()
