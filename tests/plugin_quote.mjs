import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {load, loadCertified, PublicationError} from '../tools/plugin.mjs'

const [file, source, expected, ...options] = process.argv.slice(2)
const bytes = readFileSync(file)
const lengths = [6]
const run = loadCertified(bytes, source, lengths, options)
assert.equal(load(bytes).quote, undefined)
bytes.fill(0)
lengths[0] = 0
assert.deepEqual(run.quote, JSON.parse(expected))
const { source: s, guest: g } = run.quote
for (const d of [run.quote, s, g, g.denialOps, run.quote.lengths]) assert(Object.isFrozen(d))
assert.throws(() => { run.quote = {} }, TypeError)
assert.throws(() => { g.denialOps.steps = 0 }, TypeError)
assert.deepEqual(s, {steps:59, cells:12, frames:1, calls:1})
assert.equal(g.ops, 233)
assert.equal(g.denialOps.steps, 14)
const good = [9,8,7,6,0,1]
const funds = {steps:6*s.steps, ops:6*g.ops+g.denialOps.steps, calls:3}
function request(input, steps = s.steps, host) {
  const denied = steps < s.steps
  const work = denied ? 0 : s.steps
  const ops = denied ? g.denialOps.steps : g.ops
  assert(funds.steps >= work && funds.ops >= ops)
  let reply
  try {
    reply = run(input, [steps,s.cells,s.frames,funds.calls], host)
  } catch (err) {
    if (!(err instanceof PublicationError)) throw err
    assert.equal(err.cause.message, 'sink stopped')
    reply = err.receipt
  }
  funds.steps -= work
  funds.ops -= ops
  funds.calls = reply.remaining
  return reply
}
assert.throws(() => request([0,1]), /lengths differ/)
assert.throws(() => request([-1,2,3,4,0,1]), /32-bit/)
assert.equal(request(good, 58).status, 0)
const light = request([0,2,3,4,5,6])
const heavy = request([1,2,3,4,5,6])
assert.deepEqual(light, heavy)
assert.equal(light.status, 1)
assert.equal(request(good, 59, () => false).status, 3)
assert.equal(request(good, 59, () => { throw Error('sink stopped') }).status, null)
assert.equal(request(good).status, 4)
assert.equal(request(good).status, 2)
assert.deepEqual(funds, {steps:0, ops:0, calls:0})
