import assert from 'node:assert/strict'
import {execFileSync} from 'node:child_process'
import {createHash} from 'node:crypto'
import {copyFileSync, existsSync, mkdtempSync, readFileSync, rmSync} from 'node:fs'
import {tmpdir} from 'node:os'
import {join} from 'node:path'
import {fileURLToPath} from 'node:url'
import {buildC} from '../suppliers/c.mjs'
import {MAX, costLimit} from '../suppliers/cases.mjs'
import {replay as previous} from '../suppliers/replay.mjs'
import {testPolicy} from './policy.mjs'
import {build} from './holdout/build.mjs'
import {capacity} from './holdout/cases.mjs'
import {replay} from './holdout/test.mjs'
import {check} from './analysis.mjs'

const here=fileURLToPath(new URL('.',import.meta.url))
const suppliers=join(here,'../suppliers')
const hash=bytes=>createHash('sha256').update(bytes).digest('hex')
const [which,mode]=process.argv.slice(2)
assert(['primary','bitvector'].includes(which) && ['control','score'].includes(mode),
  'expected primary|bitvector control|score')

function summarize(table) {
  const n=table.length-1
  const at=Object.fromEntries([0,1,2,3,6,32,64,256,512,n].map(i=>[i,table[i]]))
  return {ceiling:Math.max(...table),at,digest:hash(JSON.stringify(table))}
}

// Rebuild each paired Lorenz implementation as its own plugin, as in
// the original trial. An installation under the reference is a separate test.
function lorenz(file) {
  assert(process.env.LORENZ,'set LORENZ to the checker pinned in ../suppliers/PIN.md')
  const run=(...args)=>execFileSync(process.env.LORENZ,args,{encoding:'utf8',timeout:60000})
  const tmp=mkdtempSync(join(tmpdir(),'paired-'))
  try {
    const src=join(tmp,'allowance-rows.lor'), image=join(tmp,'own.wasm')
    copyFileSync(join(here,'../../../examples/plugins/allowance-rows.lor'),src)
    copyFileSync(file,src+'lib')
    run('compile',src,image,'--pages','1')
    const report=JSON.parse(run('certify',src,image,'--pages','1','--lengths','512','--quote-table'))
    const bytes=readFileSync(image)
    assert.equal(report.rows.length,513)
    return {table:report.rows.map(row=>row[4]),imageOps:report.imageOps,
      bytes:bytes.length,sha256:hash(bytes),replay:previous(bytes,report)}
  } finally { rmSync(tmp,{recursive:true,force:true}) }
}

function record(id,bytes,n) {
  const {table,ms,failure}=check(which,bytes,n)
  const result={id,which,n,bytes:bytes.length,sha256:hash(bytes),ms}
  if (table) {
    Object.assign(result,summarize(table))
    if (process.env.TABLES) result.table=table
  } else {
    assert(failure)
    result.failure=failure
  }
  return {result,table}
}

function payment(id,file,lib,old) {
  const bytes=buildC(file)
  const {result,table}=record(id,bytes,512)
  // Refused programs still have to pass the original replay. Its meter
  // limit cannot earn a successful analysis or a price comparison.
  const limits=table ?? Array.from({length:513},(_,i)=>costLimit(i>>1))
  result.replay=testPolicy(bytes,limits)
  const paired=lorenz(lib)
  if (old) {
    assert.equal(bytes.length,old.cBytes)
    assert.equal(result.replay.samples,old.c.samples)
    assert.equal(result.replay.denials,old.c.denials)
    for (const [name,[actual]] of Object.entries(old.c.usage))
      assert.equal(result.replay.usage[name][0],actual)
    assert.equal(paired.bytes,old.standalone.bytes)
    assert.equal(paired.imageOps,old.standalone.image)
    assert.deepEqual(paired.replay,old.self)
  } else {
    const baseline=previous(bytes)
    for (const [name,[actual]] of Object.entries(baseline.usage))
      assert.equal(result.replay.usage[name][0],actual)
  }
  const {table:prices,...summary}=paired
  result.paired={...summary,...summarize(prices)}
  if (process.env.TABLES) result.paired.table=prices
  if (table) {
    const won=table.map((price,i)=>price<=prices[i])
    result.noHigher=won.filter(Boolean).length
    result.noHigherEven=won.filter((x,i)=>x && i%2===0).length
    result.competitive=result.ceiling<=result.paired.ceiling
  }
  return result
}

async function fresh(task,seat) {
  const id=task+'-'+seat, src=join(here,'attempts',id,'supplier.c')
  if (!existsSync(src)) return {id,which,invalid:'missing'}
  let bytes
  try { bytes=await build(task,src) }
  catch { return {id,which,invalid:'build'} }
  const n=capacity[task]
  // Screen business logic with the original bytes first. Any disagreement
  // introduced by the meter or a proposed bound then aborts the experiment.
  try { replay(task,bytes) }
  catch (err) { return {id,which,invalid:'bare replay',reason:err.message.slice(0,100)} }
  const {result,table}=record(id,bytes,n)
  result.replay=replay(task,bytes,table ?? Array(n+1).fill(MAX))
  return result
}

function emit(record) { console.log(JSON.stringify(record)) }

if (mode==='control') {
  emit(payment('control',join(suppliers,'control.c'),join(here,'../batch/supplier.lorlib')))
} else {
  const old=readFileSync(join(suppliers,'final.jsonl'),'utf8').trim().split('\n').map(JSON.parse)
  assert.equal(old.length,8)
  for (const [j,prior] of old.entries()) {
    const id=String(j+1),dir=join(suppliers,'attempts',id)
    emit(payment(id,join(dir,'supplier.c'),join(dir,'supplier.lorlib'),prior))
  }
  for (const task of Object.keys(capacity)) for (const seat of [1,2]) emit(await fresh(task,seat))
}
