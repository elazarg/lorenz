// Only publish a normal return. Three hosts use the same private instances,
// inputs and instruction meter. Omit calibration and setup from the budget.
import assert from 'node:assert/strict'
import {createHash} from 'node:crypto'
import {execFileSync} from 'node:child_process'
import {readFileSync} from 'node:fs'
import {join} from 'node:path'
import {fileURLToPath} from 'node:url'
import {tasks,lengths,make,mixed} from './cases.mjs'
import {MAX,guest} from './meter.mjs'

function serve(policy,items,budget) {
  let idle = budget, completed = 0, skipped = 0, cutoffs = 0, discarded = 0, useful = 0
  for (const r of items) {
    const cap = policy === 'fuel' ? idle : policy === 'measured' ? r.estimate : r.quote
    if (!cap || cap > idle) {
      ++skipped
      continue
    }
    const {result,spent} = r.run(r.input,cap)
    idle -= spent
    assert(idle >= 0)
    if (!result) {
      assert.notEqual(policy,'proof','proved quote caused a cutoff')
      discarded += spent
      ++cutoffs
      continue
    }
    assert.deepEqual(result,r.expected)
    useful += spent
    ++completed
  }
  assert.equal(idle + useful + discarded,budget)
  assert.equal(completed + skipped + cutoffs,items.length)
  return {completed,skipped,cutoffs,discarded,useful,idle}
}

function exercise(run,task,n,variant,quote) {
  const {input,check} = make(task,n,variant)
  const expected = run(input).result
  check(expected)
  const {result,spent} = run(input,MAX)
  assert.deepEqual(result,expected)
  if (quote !== null) assert(spent <= quote,'measured work exceeded a proved quote')
  assert.deepEqual(run(input,spent),{result,spent})
  assert.deepEqual(run(input,spent-1),{spent:spent-1,result:null})
  return {run,input,expected,spent}
}

function limit(row,n) {
  const options = Object.entries(row.limits)
    .filter(([k,q]) => Number(k) >= n && Number.isSafeInteger(q) && q > 0)
    .map(([,q]) => q)
  return options.length ? Math.min(...options) : null
}

function compare(items,budget) {
  const r = {calls:items.length,budget}
  for (const policy of ['proof','fuel','measured']) r[policy] = serve(policy,items,budget)
  return r
}

export function score(folder,records) {
  assert.deepEqual(records.map(row => row.name),tasks)
  const test = [], guests = {}
  let budget=0, common=0, accepted=0
  for (const row of records) {
    if (row.failure === 'build') continue
    const task = row.name, bytes = readFileSync(join(folder,task+'.wasm'))
    assert.equal(createHash('sha256').update(bytes).digest('hex'),row.sha256)
    const run = guest(bytes)
    const certified = limit(row,4096) !== null
    if (certified) ++accepted
    let training=0, work=0, max=0
    for (const n of lengths) {
      const quote = limit(row,n)
      assert.equal(quote !== null,certified)
      const [a,b] = [0,1].map(v => exercise(run,task,n,v,quote).spent)
      training += a+b
      const estimate = Math.ceil(Math.max(a,b)*1.25)
      for (const v of [2,3,4,5]) {
        const {input,expected,spent} = exercise(run,task,n,v,quote)
        work += spent
        max = Math.max(max,spent)
        test.push({run,input,quote,estimate,expected})
      }
    }
    guests[task] = {training,work,max}
    budget += training
    if (certified) common += training
  }
  const order = mixed(test)
  const all = compare(order,budget)
  const subset = common ? compare(order.filter(x => x.quote !== null),common) : null
  return {accepted,guests,all,subset,stopForCoverage:accepted<6,
    stopForFuel:all.fuel.completed >= all.proof.completed && all.fuel.discarded <= all.proof.idle}
}

function control() {
  const raw = execFileSync('wat2wasm',[fileURLToPath(new URL('refuse.wat',import.meta.url)),'--output=-'])
  const run = guest(raw)
  assert.deepEqual(run(Buffer.alloc(7),5000),{spent:5000,result:null})
  for (const n of [0,6,8,4096]) assert.equal(run(Buffer.alloc(n),5000).result.status,5)
  const input = Buffer.alloc(8)
  const {result:expected,spent} = run(input,MAX)
  const full = {run,input,expected,quote:spent,estimate:spent-1}
  const q = compare([full,{...full,quote:null}],spent+1)
  assert.equal(q.proof.completed,1)
  assert.equal(q.fuel.cutoffs,1)
  assert.equal(q.measured.cutoffs,1)
}

control()
if (process.argv.length === 4) {
  const records = readFileSync(process.argv[3],'utf8').trim().split('\n').map(JSON.parse)
  console.log(JSON.stringify(score(process.argv[2],records),null,2))
} else {
  assert.deepEqual(process.argv.slice(2),['--control'])
  console.log('queue controls passed')
}
