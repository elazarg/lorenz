// Compare a checked service request with projecting a policy reader in JS.
// Compile once per source, then certify the same bytes at each input shape.
import assert from 'node:assert/strict'
import {execFileSync} from 'node:child_process'
import {mkdtempSync, readFileSync, rmSync} from 'node:fs'
import {tmpdir} from 'node:os'
import {join} from 'node:path'
import {fileURLToPath} from 'node:url'
import {loadCertified} from '../../../tools/plugin.mjs'

const root = fileURLToPath(new URL('../../../', import.meta.url))
const cli = process.env.LORENZ ||= join(root, '.lake/build/bin/lorenz')
const flags = ['--pages', '1']
function compile(name) {
  const src = join(root, 'examples/plugins', name + '.lor')
  const dir = mkdtempSync(join(tmpdir(), 'lorenz-lookup-'))
  const file = join(dir, 'guest.wasm')
  const ready = new Map()
  try {
    execFileSync(cli, ['compile', src, file, ...flags])
    const bytes = readFileSync(file)
    return (...lengths) => {
      const key = lengths.join(',')
      if (!ready.has(key)) {
        const run = loadCertified(bytes, src, lengths, flags)
        assert.equal(run.quote.guest.pages, 1)
        ready.set(key, run)
      }
      return ready.get(key)
    }
  } finally { rmSync(dir, {recursive:true, force:true}) }
}
const allowance = compile('allowance'), payout = compile('payout-lengths')
const max = 0xffffffff
const snapshot = new Map()
for (let key = 0; key < 99999; ++key) snapshot.set(key, 1000)
snapshot.set(max, max).set(501, 3500).set(733, 1200).set(99998, 0)
assert.equal(snapshot.size, 100000)

// Independent natural-number model. Even the largest possible sum fits in 40 bits.
function reference(batch, control) {
  const sums = new Map(), queries = []
  const invalid = {queries, offer:null}
  if (batch.length % 2) return invalid
  let total = 0
  for (let i = 0; i < batch.length; i += 2) {
    const key = batch[i], amount = batch[i+1]
    if (!amount) return invalid
    total += amount
    sums.set(key, (sums.get(key) ?? 0) + amount)
  }
  if (total !== control) return invalid
  const offer = []
  for (const [key, amount] of sums) {
    const value = snapshot.get(key) ?? null
    queries.push({key, value})
    if (value === null) return invalid
    offer.push(key, amount, value - amount)
  }
  return offer.some(x => x < 0) ? invalid : {queries, offer}
}

// A strong host control. Validate first, query each distinct id once, and
// end before guest activation if the batch is malformed or a key is missing.
function project(batch, control, limits) {
  if (batch.length % 2) return null
  const ids = new Set(), policy = new Map()
  let left = control
  for (let i = 0; i < batch.length; i += 2) {
    const amount = batch[i+1]
    if (!amount || amount > left) return null
    left -= amount
    ids.add(batch[i])
  }
  if (left) return null
  for (const id of ids) {
    const cap = limits(id)
    if (cap === null) return null
    policy.set(id, cap)
  }
  return policy
}

function compare(name, batch, control, accept = true) {
  const want = reference(batch, control)
  for (const native of [true, false]) {
    const queries = [], offers = []
    function limits(key) {
      const value = snapshot.get(key) ?? null
      queries.push({key, value})
      return value
    }
    const policy = native ? null : project(batch, control, limits)
    const label = name + (native ? ' lookup' : ' projected')
    if (!native) assert.equal(policy === null, (want.queries.length === 0 && want.offer === null) ||
      want.queries.at(-1)?.value === null)
    if (!native && !policy) {
      assert.deepEqual({queries, offer:null}, want)
      console.log(label, 'host stopped before guest, reads=' + queries.length)
      continue
    }
    const rows = policy && [...policy].flat()
    const run = native ? allowance(batch.length) : payout(batch.length, rows.length)
    const {source:q, guest:g} = run.quote
    const args = [q.steps, q.cells, q.frames, q.calls, control]
    function publish(words) {
      offers.push(words)
      return accept
    }
    const reply = native ? run(batch, args, {limits, publish}) :
      run([batch, rows], args, pairs => {
        const triples = []
        for (let i = 0; i < pairs.length; i += 2)
          triples.push(pairs[i], pairs[i+1], policy.get(pairs[i]) - pairs[i+1])
        return publish(triples)
      })
    assert.deepEqual(queries, want.queries)
    assert.deepEqual(offers, want.offer === null ? [] : [want.offer])
    const spent = offers.length + (native ? queries.length : 0)
    const status = offers.length ? (accept ? 4 : 3) : (queries.at(-1)?.value === null ? 5 : 1)
    const sent = native ? want.offer : want.offer?.filter((_, i) => i % 3 !== 2) ?? null
    const attempts = offers.length ? [{port:'publish', accepted:accept}] : []
    assert.deepEqual(reply, {status, sent, spent, remaining:q.calls-spent,
      ...(native ? {queries, attempts} : {})})
    console.log(label, 'steps=' + q.steps, 'cells=' + q.cells, 'ops=' + g.ops,
      'frames=' + q.frames, 'guestFrames=' + g.frames, 'pages=' + g.pages,
      'reads=' + queries.length, 'offers=' + offers.length,
      'status=' + status, 'calls=' + q.calls, 'spent=' + spent, 'remaining=' + reply.remaining)
    if (name === 'sample') console.log(JSON.stringify({guest:reply, report:offers[0]}))
  }
}

const sample = [501,2500,733,1200,501,700]
assert.deepEqual(reference(sample, 4400).offer, [501,3200,300,733,1200,0])
compare('sample', sample, 4400)
compare('refused', sample, 4400, false)
compare('empty', [], 0)
compare('zero-id', [0,1], 1)
compare('max', [max,max], max)
compare('odd', [501,1,733], 1)
compare('zero-amount', [501,1,733,0], 1)
compare('overflow', [1,max,2,1], 0)
compare('wrong-total', sample, 4399)
compare('missing', [501,1,99999,1,733,1], 3)
compare('zero-cap', [99998,1,733,1], 2)
compare('over', [501,3500,733,1,501,1], 3502)
compare('repeat', Array(256).fill([7,1]).flat(), 256)
compare('distinct', Array.from({length:256}, (_, i) => [i,1]).flat(), 256)

// Exhaustion can stop a request between lookups or just before publication.
const run = allowance(sample.length)
const {steps, cells, frames, calls} = run.quote.source
const plan = reference(sample, 4400).queries
for (let n = 0; n <= plan.length; ++n) {
  const reply = run(sample, [steps, cells, frames, n, 4400],
    {limits:key => snapshot.get(key), publish:assert.fail})
  assert.deepEqual(reply, {status:2, sent:null, spent:n, remaining:0,
    queries:plan.slice(0, n), attempts:[]})
}
for (const grant of [[steps-1,cells,frames], [steps,cells-1,frames], [steps,cells,frames-1]]) {
  const reply = run(sample, [...grant, calls, 4400], {limits:assert.fail, publish:assert.fail})
  assert.deepEqual(reply, {status:0, sent:null, spent:0, remaining:calls, queries:[], attempts:[]})
}
console.log('Matched reports, service traces, exhausted call grants and admission denials.')
