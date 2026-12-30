// LORENZ=.lake/build/bin/lorenz node experiments/review/batch/check.mjs
// The reference uses ordinary arrays, natural-number sums and a Map.
// Only the comparison harness below invokes the compiled service.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {openBatch} from './driver.mjs'
import {installSupplier} from './budget.mjs'

const max = 0xffffffff
// The external interpreters take synchronous replies and have a step cap.
// In replay mode emit one JSON stream with the fixed cases they can run.
const replay = process.argv.includes('--replay') ? {sessions:[]} : null
function select(args) {
  if (!args.length) return 'original'
  if (args.length === 1 && ['--fast','--rows','--slots'].includes(args[0])) return args[0].slice(2)
  if (args.length === 3 && args[0] === '--supplier') return installSupplier(args[1],readFileSync(args[2]))
  throw Error('usage: node check.mjs [--replay] [--fast | --rows | --slots | --supplier LIBRARY WASM]')
}
const provider = select(process.argv.slice(2).filter(x => x !== '--replay'))
const records = typeof provider === 'object' || provider === 'rows' || provider === 'slots'
const defaultGrant = [100000,16384,2]
function encode(words) {
  const bytes = []
  for (let x of words) {
    while (x >= 128) {
      bytes.push(128 + x % 128)
      x = Math.floor(x / 128)
    }
    bytes.push(x)
  }
  return Buffer.from(bytes)
}

function decode(bytes) {
  const words = []
  for (let i = 0; i < bytes.length;) {
    const start = i
    let n = 0, b
    do {
      if (i === bytes.length || i - start === 5) return null
      b = bytes[i]
      n += (b % 128) * 128 ** (i - start)
      i++
    } while (b >= 128)
    if (n > max || encode([n]).length !== i - start) return null
    words.push(n)
  }
  return words
}

// The row traversal emits at most one triple per input pair. The
// word traversals reserve 2n words. Each query needs a whole triple.
function price(name, n) {
  const reads = Math.min(256, Math.floor(2*n / 3))
  if (name === 'decode') return {steps:42*n + 13, cells:2*n, frames:1, calls:1}
  if (name === 'allowance' && records) {
    const r = Math.floor(n/2)
    return {steps:32*r*r + (provider === 'slots' ? 93 : 80)*r + 37 + 4*Math.min(256, r),
      cells:n + 6*r, frames:1, calls:Math.min(256, r) + 1}
  }
  if (name === 'allowance') return {
    steps:(provider === 'fast' ? 13 : 21)*n*n + 48*n + 41 + 4*reads, cells:5*n, frames:1, calls:reads + 1
  }
  return {steps:3*n + 170, cells:2*n + 8, frames:1, calls:1}
}

// Stage two dense owners, then plan a suffix of n words. A failed
// reservation returns the copy and write budget. Success runs a second
// pass, holds both allocations while copying, then releases the old one.
function extend(d, n, [fuel, space, depth]) {
  const live = d + n + 2
  if (space < live || depth < 2) return null
  const grow = n ? Math.max(d+n, 2*d) : 0
  const fits = space >= live + grow
  const stage = d + n + 6, pass = 3*n + 1
  const work = stage + pass + 4 + n + (grow ? d : 0) + (fits ? pass : 0)
  if (fuel < work) return null
  return {
    tag:fits ? 'left' : 'right', capacity:fits && grow ? grow : d,
    usage:{
      steps:{peak:work, refund:fits ? 0 : d+n},
      cells:{peak:live + (fits ? grow : 0), refund:fits && grow ? d : 0},
      frames:{peak:2, refund:2}
    }
  }
}

function reference(audit, request, accept) {
  const {bytes, control, limits, calls, owner = defaultGrant, caps = {}} = request
  const r = {spent:0, remaining:calls, stages:[], queries:[], tag:null, capacity:null,
    usage:null, regrant:null, handoff:null}
  const expected = {receipt:r, offers:[], audit, packets:{}}
  let stage
  function enter(name, length) {
    const source = price(name, length)
    const grant = {...source, calls:r.remaining}
    for (const [k,v] of Object.entries(caps[name] ?? {})) grant[k] = Math.min(v, source[k])
    const allowed = ['steps','cells','frames'].every(k => grant[k] === source[k])
    stage = {name, length, source, grant, reservedSteps:allowed ? source.steps : 0,
      status:4, spent:0, remaining:r.remaining}
    r.stages.push(stage)
    return allowed
  }
  function charge() {
    if (!r.remaining) return false
    r.spent++
    r.remaining--
    stage.spent++
    stage.remaining--
    return true
  }
  function finish(reason) {
    r.reason = reason
    r.compactedCapacity = expected.audit.length
    if (reason !== 'overflow') stage.status = {
      denied:0, invalid:1, 'owner-denied':1, quota:2, refused:3,
      space:3, accepted:4, missing:5, aborted:null
    }[reason]
    return expected
  }

  if (bytes.length > 13104) return finish('overflow')
  if (!enter('decode', bytes.length)) return finish('denied')
  const batch = decode(bytes)
  if (!batch) return finish('invalid')
  if (!charge()) return finish('quota')
  expected.packets.decode = batch
  if (batch.length > 512) return finish('overflow')
  if (!enter('allowance', batch.length)) return finish('denied')
  if (batch.length % 2) return finish('invalid')
  const totals = new Map()
  let sum = 0  // At most 256 unsigned amounts, so the sum is exact below 2^40.
  for (let i = 0; i < batch.length; i += 2) {
    const key = batch[i], amount = batch[i+1]
    if (!amount) return finish('invalid')
    sum += amount
    totals.set(key, (totals.get(key) ?? 0) + amount)
  }
  if (sum !== control) return finish('invalid')
  const suffix = []
  for (const [key, amount] of totals) {
    if (!charge()) return finish('quota')
    const value = limits.has(key) ? limits.get(key) : null
    if (value !== null && (!Number.isInteger(value) || value < 0 || value > max)) {
      r.queries.push({key, aborted:true})
      return finish('aborted')
    }
    r.queries.push({key, value})
    if (value === null) return finish('missing')
    suffix.push(key, amount, value - amount)
  }
  if (suffix.some(x => x < 0)) return finish('invalid')
  if (!charge()) return finish('quota')
  expected.packets.allowance = suffix

  const d = audit.length, n = suffix.length
  if (d+n > 4096) return finish('overflow')
  r.handoff = {stagingSteps:d+n+6, compactedWords:0}
  if (!enter('append', n)) return finish('denied')
  const proposal = extend(d, n, owner)
  if (!proposal) return finish('owner-denied')
  // Even with no credit the guest has already written the footer.
  const {tag, capacity, usage} = proposal
  expected.draft = [...(tag === 'left' ? suffix : []), tag === 'left' ? 1 : 2, capacity,
    ...['steps','cells','frames'].flatMap(k => [usage[k].peak, usage[k].refund])]
  if (!charge()) return finish('quota')
  expected.packets.append = expected.draft
  Object.assign(r, proposal)
  if (r.tag === 'right') return finish('space')
  expected.offers.push(suffix)
  if (typeof accept !== 'boolean') return finish('aborted')
  if (!accept) return finish('refused')
  expected.audit = audit.concat(suffix)
  r.handoff.compactedWords = expected.audit.length
  r.regrant = [owner[0] - r.usage.steps.peak, owner[1], owner[2]]
  return finish('accepted')
}

const outcomes = new Map()
function trial(prefix) {
  const app = openBatch(prefix, replay, provider), rows = []
  if (replay) replay.sessions.push({prefix, rows})
  let audit = prefix.slice()
  return (label, request, accept = true) => {
    const want = reference(audit, request, accept), offers = []
    const got = app.run(request, suffix => {
      offers.push([...suffix])
      if (accept === 'throw') throw Error('cancelled by test')
      return accept
    })
    // Do not force the source model to predict compiler-specific instruction counts.
    const stages = got.stages.map(({guest, reservedOps, ...stage}) => {
      assert.equal(guest.pages, 1, label)
      const short = ['steps','cells','frames'].find(k => stage.grant[k] < stage.source[k])
      assert.equal(reservedOps, short ? guest.denialOps[short] : guest.ops, label)
      return stage
    })
    assert.deepEqual({...got, stages}, want.receipt, label)
    assert.deepEqual(offers, want.offers, label)
    assert.deepEqual(app.read(), want.audit, label)
    if (replay) {
      const packets = replay.packets.splice(0)
      assert.deepEqual(packets, stages.map(s => want.packets[s.name] ?? null), label)
      const {bytes, control, limits, calls, owner = defaultGrant} = request
      rows.push({label, bytes:[...bytes], control, limits:[...limits], calls, owner, accept,
        receipt:got, packets, draft:want.draft, offers, audit:want.audit})
    }
    audit = want.audit
    outcomes.set(got.reason, (outcomes.get(got.reason) ?? 0) + 1)
    return got
  }
}

// A fixed wire vector independent of the fixture encoder. ID 624485
// appears twice with payments of 129 and 127 around another payment.
const fixture = {
  bytes:Buffer.from('e58e2681011f03e58e267f', 'hex'), control:259, calls:5,
  limits:new Map([[624485,260], [31,20]])
}
assert.deepEqual(reference([], fixture, true).audit, [624485,256,4,31,3,17])
trial([])('held out', fixture)

const limits = new Map([[501,3500], [733,1200], [0,1], [42,0], [max,max]])
const bytes = encode([501,2500,733,1200,501,700])
const sample = {bytes, control:4400, limits, calls:5}
const check = trial([777,1,0])
const run = (name, change, accept) => check(name, {...sample, ...change}, accept)
for (let calls = 0; calls < 5; ++calls) run('credit ' + calls, {calls})
for (const [name,n] of [['decode',bytes.length], ['allowance',6], ['append',6]]) {
  for (const k of ['steps','cells','frames']) {
    run(name + ' short ' + k, {caps:{[name]:{[k]:price(name,n)[k]-1}}})
  }
}
for (const tail of [[128], [128,0], [255,255,255,255,16], [128,128,128,128,128,1]]) {
  run('bad suffix ' + tail, {bytes:Buffer.from([...bytes, ...tail])})
}
for (const [name,words,control] of [
  ['odd',[501,5,733],5], ['zero',[501,0],0], ['wrapped',[0,max,501,1],0],
  ['wrong total',[733,2],3], ['over cap',[501,3500,733,1,501,1],3502],
  ['missing',[501,1,999,1,733,1],3], ['missing after zero cap',[42,1,999,1],2]
]) run(name, {bytes:encode(words), control})
if (!replay) run('aborted lookup', {limits:new Map(limits).set(733,max+1)})
run('too many words', {bytes:Buffer.alloc(513)})
run('too many bytes', {bytes:Buffer.alloc(13105)})
run('owner staging short', {owner:[1000,10,2]})
run('owner refusal draw short', {owner:[46,19,2]})
run('owner depth short', {owner:[1000,20,1]})
for (const reply of (replay ? [false] : [false, 'throw', null])) run('cancel ' + reply, {}, reply)
if (replay) {
  // A right result replaces the first eight candidate words with its
  // footer. Word nine survives in private scratch beyond the offer.
  const right = run('private ninth word', {bytes:encode([1,1,2,1,3,1]), control:3, calls:6,
    limits:new Map([[1,1],[2,1],[3,100]]), owner:[62,25,2]})
  assert.equal(right.reason, 'space')
}

// Holding the step grant fixed, one extra cell enables the second pass.
// No attempt before the fully funded retry can change the retained audit.
for (const [fuel, space, reason] of [[47,19,'space'], [47,20,'owner-denied'],
                                    [65,20,'owner-denied'], [66,20,'accepted']]) {
  const r = run(`frontier ${fuel}/${space}`, {owner:[fuel,space,2]})
  assert.equal(r.reason, reason)
  if (!replay) console.log('frontier', JSON.stringify({fuel, space, reason, spent:r.spent,
    capacity:r.capacity, retained:r.compactedCapacity, usage:r.usage}))
}
const grown = run('grow then compact', {bytes:encode([0,1]), control:1})
assert.deepEqual([grown.capacity, grown.compactedCapacity], [18,12])
run('empty', {bytes:encode([]), control:0, calls:3})
run('maximum word', {bytes:encode([max,max]), control:max, calls:max})
const full = Array.from({length:256}, (_, i) => [i,1])
if (!replay) run('all keys', {bytes:encode(full.flat()), control:256, limits:new Map(full), calls:259})
const boundary = trial(Array(4090).fill(1))
assert.equal(boundary('audit exact fit', sample).compactedCapacity, 4096)
assert.equal(boundary('audit overflow', sample).reason, 'overflow')

// Fresh deterministic synthetic data, including arbitrary (often malformed)
// wire batches. No request uses customer records or a live policy service.
const seed = 0x2b1d703a
let state = seed
function random(n) {
  state = (Math.imul(1664525, state) + 1013904223) >>> 0
  return Math.floor(state / 2**32 * n)
}
const exercise = replay ? null : trial([])
const keys = [0, 127, 128, 255, 16384, 2**21, 2**31, max]
for (let i = 0; !replay && i < 128; i++) {
  const policy = new Map(), words = []
  let control = 0
  for (let n = 1+random(12); n; --n) {
    const key = keys[random(keys.length)], amount = 1+random(2**24)
    words.push(key,amount)
    control += amount
    policy.set(key, (policy.get(key) ?? 0) + amount + random(100))
  }
  const request = {bytes:encode(words), control, limits:policy, calls:policy.size+3}
  switch (i % 8) {
    case 1: request.bytes = Buffer.from(Array.from({length:random(40)}, () => random(256))); break
    case 2: request.calls = random(request.calls); break
    case 3: policy.delete(words[2*random(words.length/2)]); break
    case 4: policy.set(words[0],0); break
    case 5: request.owner = [random(500), random(1000), 2]; break
  }
  exercise('seed ' + seed + ' case ' + i, request, i % 8 !== 6)
}
const total = [...outcomes.values()].reduce((a,b) => a+b, 0)
if (replay) console.log(JSON.stringify({images:replay.images, sessions:replay.sessions}))
else console.log('Matched audit contents, offers, queries, credits and resource receipts.',
  JSON.stringify({seed, total, outcomes:Object.fromEntries(outcomes)}))
