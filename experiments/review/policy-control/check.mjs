// Run from the checkout with Node, clang, wasm-ld and WABT.
import assert from 'node:assert/strict'
import {execFileSync} from 'node:child_process'
import {mkdtempSync, readFileSync, rmSync} from 'node:fs'
import {tmpdir} from 'node:os'
import {join} from 'node:path'
import {fileURLToPath} from 'node:url'
import {loadCertified} from '../../../tools/plugin.mjs'
import {metered} from './meter.mjs'

const here = fileURLToPath(new URL('.', import.meta.url))
const root = fileURLToPath(new URL('../../../', import.meta.url))
const cli = process.env.LORENZ ||= join(root, '.lake/build/bin/lorenz')
const plugins = join(root, 'examples/plugins')
const src = join(plugins, 'allowance.lor')
const MAX = 0xffffffff, WATCH = 0, UPFRONT = 1, BEFORE_IMPORTS = 2

function build(flags) {
  const dir = mkdtempSync(join(tmpdir(), 'policy-control-'))
  const out = join(dir, 'policy.wasm')
  try {
    if (flags) execFileSync(cli, ['compile', src, out, '--pages', '1', ...flags])
    else execFileSync('clang', ['--target=wasm32', '-std=c11', '-O2', '-ffreestanding',
      '-Wall', '-Wextra', '-Werror', '-nostdlib', '-Wl,--no-entry,--strip-all,--export-memory',
      '-Wl,-z,stack-size=4096,--initial-memory=65536,--max-memory=65536',
      join(here, 'policy.c'), '-o', out])
    return readFileSync(out)
  } finally { rmSync(dir, {recursive:true, force:true}) }
}

// Record actual synchronous imports, including attempted deliveries.
function raw(bytes, c) {
  let read, offer
  const host = {
    limits(id) {
      const value = read(id >>> 0)
      return c ? BigInt(value ?? 2**32) : [value ?? 0, Number(value !== null)]
    },
    publish(ptr, n) {
      const view = new DataView(e.memory.buffer, ptr, n * 4)
      return Number(offer(Array.from({length:n}, (_, i) => view.getUint32(i * 4, true))))
    }
  }
  const e = new WebAssembly.Instance(new WebAssembly.Module(bytes), {host, lorenz:host}).exports
  assert.equal(e.memory.buffer.byteLength, 65536)
  assert.throws(() => e.memory.grow(1), RangeError)
  const input = new DataView(e.memory.buffer, c ? e.input() : 0, 512 * 4)
  return ({batch, control, calls, limits, accept}, args, fuel = MAX) => {
    const queries = [], attempts = []
    let sent = null, status, spent = 0
    read = key => {
      assert(spent < calls && sent === null)
      ++spent
      const value = limits.get(key) ?? null
      queries.push({key, value})
      return value
    }
    offer = words => {
      assert(spent < calls && sent === null)
      ++spent
      sent = words
      attempts.push({port:'publish', accepted:accept})
      return accept
    }
    if (batch.length <= 512) batch.forEach((x, i) => input.setUint32(i * 4, x, true))
    if (e.fuel) e.fuel.value = fuel
    try {
      status = c ? e.run(batch.length, control, calls, ...args)
                 : e.run(batch.length, ...args, calls, control)
    } catch (error) {
      if (!(error instanceof WebAssembly.RuntimeError && /unreachable/.test(error.message) &&
            e.fuel?.value === 0)) throw error
      status = 'trap'
    }
    const receipt = {status, sent, spent, remaining:calls-spent, queries, attempts}
    return {receipt, visits:c && !e.fuel ? e.visits() : undefined,
      ops:e.fuel && fuel - (e.fuel.value >>> 0)}
  }
}

function policy(flags) {
  const bytes = build(flags), runs = new Map()
  const count = raw(metered(bytes), false)
  function at(n) {
    if (!runs.has(n)) runs.set(n, loadCertified(bytes, src, [n], ['--pages', '1', ...flags]))
    return runs.get(n)
  }
  function args(n) {
    const {steps, cells, frames} = at(n).quote.source
    return [steps, cells, frames]
  }
  return {
    bytes:bytes.length,
    quote:n => at(n).quote,
    run({batch, control, calls, limits, accept}, short = 0) {
      const grant = args(batch.length)
      grant[0] -= short
      return at(batch.length)(batch, [...grant, calls, control],
        {limits:key => limits.get(key) ?? null, publish:() => accept})
    },
    measure(r, fuel) {
      const result = count(r, args(r.batch.length), fuel)
      assert(result.ops <= at(r.batch.length).quote.guest.ops)
      return result
    }
  }
}

function replacement(kind) {
  return policy(['--replace', join(plugins,'allowance.lorlib'), join(plugins,`allowance-${kind}.lorlib`)])
}

const bytes = build(), c = raw(bytes, true), count = raw(metered(bytes), true)
const original = policy([])
const replacements = {fast:replacement('fast'), rows:replacement('rows'), slots:replacement('slots')}
const guests = {original, ...replacements}
const providers = Object.values(guests)
const order = ['C', ...Object.keys(guests)].join(', ')
console.log(`Bytes before instrumentation (${order})`, bytes.length, ...providers.map(g => g.bytes))
const limits = new Map(Array.from({length:256}, (_, i) => [i,1000]))
limits.set(501,3500).set(733,1200).set(900,0).set(MAX,MAX)
const request = (batch, control, calls = 257, accept = true) => ({batch, control, calls, limits, accept})
const sample = request([501,2500,733,1200,501,700], 4400, 3)
const full = k => request(Array.from({length:256}, (_, i) => [i % k,1]).flat(), 256)
// Same subtotals and first-seen order. Each of 127 later payments to
// ID 1 now passes 127 more nonmatching payments before the first match.
const alternating = full(2)
const grouped = request(Array.from({length:256}, (_, i) => [i < 128 ? 0 : 1,1]).flat(), 256)
assert.deepEqual(original.run(alternating), original.run(grouped))

// At payment i (zero based), examine at most i earlier groups. A failed
// credit test counts once even when it prevents the next callback.
function bound({batch, calls}) {
  if (batch.length % 2) return 0
  const m = batch.length / 2
  return m + m*(m-1)/2 + Math.min(m, calls) + 1
}

// Cross-check the guest counter on fully validated batches using insertion
// ranks in a Map. The C guest scans its rows instead.
function predict(r, receipt) {
  const pos = new Map()
  let visits = 0
  for (let i = 0; i < r.batch.length; i += 2) {
    const id = r.batch[i]
    visits += 1 + (pos.get(id) ?? pos.size)
    if (!pos.has(id)) pos.set(id, pos.size+1)
  }
  return visits + receipt.spent + Number(receipt.status === 2)
}

let checked = 0
function compare(r) {
  const want = original.run(r)
  for (const guest of Object.values(replacements)) assert.deepEqual(guest.run(r), want)
  for (const mode of [WATCH, UPFRONT, BEFORE_IMPORTS]) {
    const {receipt, visits} = c(r, [bound(r), mode])
    assert.deepEqual(receipt, want)
    assert(visits <= bound(r))
    if (want.status !== 1 || want.queries.length) assert.equal(visits, predict(r, want))
  }
  ++checked
}

for (const r of [sample, request([],0), request([],0,0), request([0,1],1),
    request([MAX,MAX],MAX), request([1,MAX,1,1],0), request([1,1,2],1),
    request([1,1,1,0],1), request(sample.batch,4401), request(sample.batch,4400,3,false),
    request([900,1,733,2],3), request([900,1,100000,1],2), request([501,1,100000,1,0,1],3),
    full(1), alternating, grouped, full(16), full(256)]) compare(r)
for (let calls=0; calls<=3; ++calls) compare({...sample,calls})
let seed = 74601
function random(max) {
  seed = (Math.imul(1664525, seed) + 1013904223) >>> 0
  return Math.floor(seed / 2**32 * max)
}
for (let i=0; i<128; ++i) {
  const batch = [], pairs = [1,2,3,4,8,32][random(6)]
  let total = 0
  for (let j=0; j<pairs; ++j) {
    const key = [0,1,501,733,MAX,900,100000][random(7)]
    const amount = 1 + random(800)
    batch.push(key,amount)
    total += amount
  }
  compare(request(batch,total,random(8),random(2) === 1))
}
assert.equal(c(request(Array(514).fill(1), 257), [MAX, WATCH]).receipt.status, 0)
console.log(checked, 'funded requests agree, including quota exhaustion and refusal')

// Tightness control for every supported pair count. Unique keys reach the
// bound even when the next credit check is the last operation.
for (let m=0; m<=256; ++m) {
  const batch = Array.from({length:m}, (_, i) => [i,1]).flat()
  for (const calls of [0, m >>> 1, m, MAX]) {
    const r = request(batch,m,calls)
    const {receipt, visits} = c(r, [bound(r), UPFRONT])
    assert.equal(visits, bound(r))
    assert.equal(receipt.status, calls > m ? 4 : 2)
    assert.equal(receipt.spent, Math.min(m+1,calls))
    const short = c(r, [bound(r)-1, UPFRONT])
    assert.deepEqual([short.visits,short.receipt.status,short.receipt.spent], [0,0,0])
  }
}
console.log('Tight upfront bound on distinct keys at every size from 0 through 256 pairs')

// Separate sensitivity check. Change only the last payee in the
// alternating batch. The third distinct key needs a scan in slots.
const lastNew = {...alternating, batch:alternating.batch.slice()}
lastNew.batch[lastNew.batch.length - 2] = 2
for (const [name,r] of Object.entries({sample, single:full(1), alternating, grouped,
    cyclic:full(16), distinct:full(256), lastNew})) {
  const want = original.run(r)
  const a = c(r, [bound(r),UPFRONT])
  assert.deepEqual(a.receipt, want)
  assert.equal(a.visits, predict(r, want))
  if (r === lastNew) {
    assert.equal(want.queries.length, 3)
    for (const g of Object.values(replacements)) assert.deepEqual(g.run(r), want)
  }
  const results = [count(r, [bound(r),UPFRONT]), ...providers.map(g => g.measure(r))]
  for (const result of results) assert.deepEqual(result.receipt, want)
  console.log(name, `pairs, payees, visits, bound, ops (${order})`,
    r.batch.length/2, want.queries.length, a.visits, bound(r), ...results.map(x => x.ops))
}

for (const [name,guest] of Object.entries(guests)) {
  for (const n of [sample.batch.length,512]) {
    const q = guest.quote(n)
    console.log(name, 'words, steps, cells, calls, guest ceiling',
      n, q.source.steps, q.source.cells, q.source.calls, q.guest.ops)
  }
}
const expected = original.run(sample)
assert.deepEqual(expected.sent, [501,3200,300,733,1200,0])
for (const [mode, budget, status, spent] of [
    [WATCH,8,4,3], [WATCH,7,6,2], [UPFRONT,10,4,3], [UPFRONT,9,0,0],
    [BEFORE_IMPORTS,8,4,3], [BEFORE_IMPORTS,7,0,0]]) {
  const {visits, receipt:r} = c(sample,[budget,mode])
  assert.deepEqual([r.status,r.spent], [status,spent])
  if (status === 4) assert.deepEqual(r, expected)
  else {
    assert.deepEqual(r.queries, expected.queries.slice(0,spent))
    assert.equal(r.sent,null)
  }
  const label = ['watch','upfront','before imports'][mode]
  console.log(label, 'grant, used, status, credits', budget,visits,r.status,r.spent)
}
for (const guest of providers) {
  const denial = guest.run(sample,1)
  assert.deepEqual([denial.status,denial.spent], [0,0])
}

// A per-instruction cutoff can arrive *after* publication. Re-run each
// instrumented image at its measured count and with one fewer tick.
for (const run of [fuel => count(sample,[10,UPFRONT],fuel),
                   ...providers.map(g => fuel => g.measure(sample,fuel))]) {
  const ops = run(MAX).ops
  assert.deepEqual(run(ops).receipt, expected)
  assert.deepEqual(run(ops-1).receipt, {...expected,status:'trap'})
}
console.log('All', 1 + providers.length, 'one-tick-short traps occurred after the publication callback.')
