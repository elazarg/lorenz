// Test reservation policies on the same funded requests. No changes to the
// original study, arrival model, host behavior or publication semantics.
import assert from 'node:assert/strict'
import {execFileSync} from 'node:child_process'
import {createHash} from 'node:crypto'
import {readFileSync} from 'node:fs'
import {join, resolve} from 'node:path'
import {fileURLToPath} from 'node:url'
import {requests as payments} from '../../review/suppliers/cases.mjs'
import {requests} from '../../review/ceilings/holdout/cases.mjs'
import {replay} from '../../review/ceilings/holdout/test.mjs'
import {testPolicy} from '../../review/ceilings/policy.mjs'

const root = fileURLToPath(new URL('../../../', import.meta.url))
const lines = text => text.trim().split('\n').map(JSON.parse)
const [folder, proofs] = process.argv.slice(2)
assert(folder && process.argv.length <= 4,'usage: node quotes.mjs MODULE_DIR [BUCKETS.jsonl]')
const tables = lines(execFileSync('lake',
  ['env','lean','--run','experiments/compiler/ceilings/Quotes.lean',resolve(folder)],
  {cwd:root,encoding:'utf8'}))
assert.deepEqual(tables.map(([name]) => name), ['frame-1','warehouse-1','7'])
const expected = []

function* funded(task,max) {
  if (task === '7') {
    for (const r of payments()) yield r.batch.length
  } else {
    for (const r of requests(task)) if (r.words && r.n <= max) yield r.n
  }
}

function reserve(lengths,table,buckets) {
  const totals = {calls:0,deployment:0,buckets:0,byLength:0}
  for (const n of lengths) {
    assert(n >= 0 && n < table.length)
    totals.calls++
    totals.deployment += table.at(-1)
    totals.buckets += buckets[n]
    totals.byLength += table[n]
  }
  return totals
}

for (const [name,table] of tables) {
  const task = name.split('-')[0]
  const bytes = readFileSync(join(folder,name+'.wasm'))
  const sha256 = createHash('sha256').update(bytes).digest('hex')
  const max = table.length - 1
  const caps = []
  for (let n = 32; n < max; n *= 2) caps.push(n)
  caps.push(max)
  for (const limit of caps)
    expected.push({name,sha256,export:'run',limit,instructions:table[limit]})
  // Rounding up is safe for these schedules. Do not assume monotonicity.
  const buckets = table.map((price,n) => {
    const upper = table[caps.find(c => c >= n)]
    assert(price <= upper && upper <= table[max])
    return upper
  })
  const observed = name === '7' ? testPolicy(bytes,table) : replay(task,bytes,table)
  const totals = reserve(funded(task,max),table,buckets)
  assert.equal(totals.calls,observed.samples)
  const sample = name === '7' ? observed.usage.sample : undefined
  if (sample) assert.deepEqual(sample,[405,566])
  console.log(JSON.stringify({name,sample,sixWords:[table.at(-1),buckets[6],table[6]],
    largest:observed.largest,uniform:reserve(table.keys(),table,buckets),
    funded:totals}))
}

if (proofs) {
  assert.deepEqual(lines(readFileSync(proofs,'utf8')),expected)
  console.log(expected.length,'fixed-cap results match the formula at each cap')
}
