// From the repo root or download, set LORENZ to the built executable.
import assert from 'node:assert/strict'
import {openFunded, quoteBatch} from './budget.mjs'

const bytes = Buffer.from('f503c413dd05b009f503bc05', 'hex')
const sample = {bytes, control:4400, limits:new Map([[501,3500],[733,1200]])}
const prior = [777,1,0], app = openFunded(prior)
const q = app.quote(bytes.length)
assert.deepEqual(q, {
  source:{steps:4414, cells:60, frames:1},
  owner:{steps:162, cells:44, frames:2},
  calls:9, guestOps:8289
})

// The caller can reserve before staging even the first byte. A short
// grant cannot touch the caller's data, snapshot or sink.
const unseen = {
  bytes:{length:12, get 0() { assert.fail('read before admission') }},
  get limits() { assert.fail('snapshot before admission') },
  get control() { assert.fail('control before admission') }
}
for (const role of ['source','owner']) {
  for (const k of ['steps','cells','frames']) {
    const grant = {...q, [role]:{...q[role], [k]:q[role][k]-1}}
    assert.deepEqual(app.run(unseen, grant, assert.fail),
      {reason:'unfunded', short:role+'.'+k, quote:q, spent:0})
  }
}
for (const k of ['calls','guestOps']) {
  assert.deepEqual(app.run(unseen, {...q, [k]:q[k]-1}, assert.fail),
    {reason:'unfunded', short:k, quote:q, spent:0})
}
assert.deepEqual(app.read(), prior)
assert.throws(() => app.quote(13105), RangeError)
assert.throws(() => quoteBatch(0,4097), RangeError)

for (const [change, reason] of [
  [{bytes:Buffer.from([128])}, 'invalid'],
  [{bytes:Buffer.alloc(513)}, 'overflow'],
  [{bytes:Buffer.alloc(13104)}, 'overflow'],
  [{limits:new Map([[501, 3500]])}, 'missing'],
  [{control:4401}, 'invalid']
]) {
  const request = {...sample,...change}
  const result = app.run(request, app.quote(request.bytes.length), assert.fail)
  assert.equal(result.reason, reason)
  assert.deepEqual(app.read(), prior)
}
for (const reply of [false, 'stop', true]) {
  const result = app.run(sample, q, report => {
    assert.deepEqual(report,[501,3200,300,733,1200,0])
    assert.throws(() => app.run(sample, q), /reenter/)
    if (reply === 'stop') throw Error('external interruption')
    return reply
  })
  assert.equal(result.reason, reply === 'stop' ? 'aborted' : reply ? 'accepted' : 'refused')
  assert.deepEqual(result.reserved,
    {source:{steps:1806,cells:30,frames:1}, guestOps:3479})
  assert.equal(result.spent, 5)
  assert.equal(result.remaining, 4)
  if (reply === true) {
    assert.deepEqual(app.read(), prior.concat([501,3200,300,733,1200,0]))
    console.log(JSON.stringify({quote:q, reserved:result.reserved,
      spent:result.spent, remaining:result.remaining, audit:app.read()}))
  } else assert.deepEqual(app.read(), prior)
}

const full = openFunded(Array(4096).fill(42))
assert.equal(full.run(sample, full.quote(12), assert.fail).reason, 'overflow')
const empty = full.run({bytes:[],control:0,limits:new Map()}, full.quote(0))
assert.equal(empty.reason, 'accepted')
assert.equal(empty.spent, 3)
assert.deepEqual(empty.reserved, {source:{steps:224,cells:8,frames:1}, guestOps:559})
assert.equal(full.read().length, 4096)

for (const [n,ops] of [[2,1157],[511,8996695],[512,9031727],[2560,9150511],[2561,148587],[13104,760081]]) {
  assert.equal(quoteBatch(n).guestOps, ops)
}
assert.deepEqual(quoteBatch(13104), {
  source:{steps:550381,cells:26208,frames:1}, owner:{steps:0,cells:0,frames:0},
  calls:1, guestOps:760081
})

// A maximum-width encoding of 512 words still reaches the policy gate.
// Adding one byte rules that out, even on malformed input.
const widest = Array(512).fill([255,255,255,255,15]).flat()
const atLimit = app.run({bytes:widest, control:1, limits:new Map()}, app.quote(2560), assert.fail)
assert.deepEqual(atLimit.stages.map(s => s.name), ['decode','allowance'])
assert.equal(atLimit.reason, 'invalid')
for (const [last, reason, spent] of [[0,'overflow',1], [128,'invalid',0]]) {
  const request = {bytes:widest.concat(last),control:1,
    get limits() { assert.fail('snapshot unreachable above the limit') }}
  const result = app.run(request, app.quote(2561), assert.fail)
  assert.deepEqual(result.stages.map(s => s.name), ['decode'])
  assert.equal(result.reason, reason)
  assert.equal(result.spent, spent)
}
