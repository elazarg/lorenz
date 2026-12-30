// node experiments/review/grouping/check.mjs  (built Lorenz and WABT)
import assert from 'node:assert/strict'
import {execFileSync, spawnSync} from 'node:child_process'
import {mkdtempSync, readFileSync, rmSync, writeFileSync} from 'node:fs'
import {join} from 'node:path'
import {fileURLToPath} from 'node:url'
import {metered} from '../policy-control/meter.mjs'
import {program, variants} from './programs.mjs'

const here = fileURLToPath(new URL('.', import.meta.url))
const cli = process.env.LORENZ || join(here,'../../../.lake/build/bin/lorenz')
const examples = join(here,'../../../examples/plugins')
const MAX = 0xffffffff
const run = (...args) => execFileSync(cli,[...args,'--pages','1'],{encoding:'utf8'})

// Real and instrumented guests share the same protocol. Observe every host
// import, not just a final status or a successful publication.
function guest(bytes, pay) {
  let r, sent, queries
  const e = new WebAssembly.Instance(new WebAssembly.Module(bytes), {lorenz:{
    limits(key) {
      assert(pay && sent === null && queries.length < r.calls)
      const value = r.limit(key >>> 0)
      queries.push([key >>> 0,value])
      return [value ?? 0, Number(value !== null)]
    },
    publish(ptr,n) {
      assert(sent === null && queries.length < r.calls)
      const v = new DataView(e.memory.buffer,ptr,4*n)
      sent = Array.from({length:n},(_,i) => v.getUint32(i*4,true))
      return Number(r.accept)
    }
  }}).exports
  assert.equal(e.memory.buffer.byteLength,65536)
  const view = new DataView(e.memory.buffer,0,512*4)
  return (request,grant) => {
    r = request; sent = null; queries = []
    if (r.batch.length <= 512) r.batch.forEach((x,i) => view.setUint32(i*4,x,true))
    if (e.fuel) e.fuel.value = MAX
    const status = e.run(r.batch.length,...grant,r.calls,...(pay ? [r.control] : []))
    return {receipt:{status,queries,sent}, ops:e.fuel && MAX - (e.fuel.value >>> 0)}
  }
}

function expected(pay,{batch,control,limit,calls,accept},denied) {
  const queries = [], out = [], rows = new Map()
  const reply = (status,sent=null) => ({status,queries,sent})
  if (denied || batch.length > 512) return reply(0)
  if (batch.length % 2) return reply(1)
  let sum = 0
  for (let i=0; i<batch.length; i+=2) {
    const k = batch[i], x = batch[i+1], [n,peak] = rows.get(k) ?? [0,0]
    if (pay && x === 0) return reply(1)
    sum += x // exact through 256 unsigned words
    rows.set(k, [n + (pay ? x : 1), Math.max(peak,x)])
  }
  if (pay && sum !== control) return reply(1)
  for (const [k,[n,peak]] of rows) {
    if (!pay) { out.push(k,n,peak); continue }
    if (queries.length === calls) return reply(2)
    const value = limit(k)
    queries.push([k,value])
    if (value === null) return reply(5)
    out.push(k,n,value - n)
  }
  if (pay && out.some(x => x < 0)) return reply(1)
  if (queries.length === calls) return reply(2)
  return reply(accept ? 4 : 3,out)
}

function build(dir,pay,name) {
  const {provider,client} = program(pay,name), prefix = join(dir,name)
  writeFileSync(prefix+'.lorlib',provider)
  writeFileSync(prefix+'.lor',client.replace(/use .*;/,'use "'+name+'.lorlib";'))
  run('compile',prefix+'.lor',prefix+'.wasm')
  const bytes = readFileSync(prefix+'.wasm')
  const plain = guest(bytes,pay), count = guest(metered(bytes),pay)
  function replace(path) {
    const r = spawnSync(cli,['certify',path+'.lor',prefix+'.wasm','--replace',path+'.lorlib',prefix+'.lorlib','--pages','1'],{encoding:'utf8'})
    if (r.status === 0) return 'yes'
    if (/pass price unproved/.test(r.stderr)) return 'price'
    if (/changed the record fields/.test(r.stderr)) return 'fields'
    throw Error(r.stderr)
  }
  const against = pay ? [replace(join(examples,'allowance')),replace(join(examples,'allowance-rows'))]
                      : [replace(join(dir,'rows'))]
  const quotes = new Map()
  function at(n) {
    if (!quotes.has(n)) quotes.set(n,JSON.parse(run('certify',prefix+'.lor',prefix+'.wasm','--lengths',String(n),'--quote-json')))
    return quotes.get(n)
  }
  const {guest:q,source:c} = at(512)
  assert.equal(q.bytes,bytes.length)
  console.log(name, ...against,q.bytes,q.locals,q.stack,q.control,c.cells,c.steps,q.ops,at(6).source.steps,at(6).source.cells,at(6).source.calls,at(6).guest.ops)
  return (r,short=-1) => {
    const {guest,source:{steps,cells,frames}} = at(Math.min(r.batch.length,512))
    const grant = [steps,cells,frames]
    if (short >= 0) --grant[short]
    const want = expected(pay,r,short>=0)
    const actual = count(r,grant)
    assert.deepEqual(actual.receipt,want)
    assert.deepEqual(plain(r,grant).receipt,want)
    assert(actual.ops <= guest.ops)
    return actual.ops
  }
}

function check(dir,pay) {
  console.log(pay ? 'payments replace-original replace-rows' : 'devices replace-rows',
    'bytes locals stack control cells steps ceiling sample-steps sample-cells sample-calls sample-ceiling')
  const all = variants.map(name => build(dir,pay,name))
  const req = (batch,control=0,calls=257,limit=()=>1000,accept=true) => ({batch,control,calls,limit,accept})
  let tests=0
  function compare(r,short=-1) {
    ++tests
    return all.map(run => run(r,short))
  }
  const sample = req([501,2500,733,1200,501,700],4400,3,k=>k===501?3500:1200)
  const full = key => req(Array.from({length:256},(_,i) =>
    [pay ? key(i) : (Math.imul(key(i),0x9e3779b1) + 0x80f00007)>>>0,
     pay ? 1 : Math.imul(i,0x852718c9)>>>0]).flat(),256)
  const batches = {sample,identical:full(()=>0),alternating:full(i=>i%2),grouped:full(i=>i>>7),
    late1:full(i=>i<128?i:128),late2:full(i=>i<128?0:1+i%2),late3:full(i=>i<128?0:1+i%3),
    cycle16:full(i=>i%16),blocks16:full(i=>i>>4),lowbits:full(i=>(i%16)<<20),mirror:full(i=>Math.min(i,255-i)),distinct:full(i=>i)}
  console.log('ticks', ...variants)
  for (const [name,r] of Object.entries(batches)) console.log(name,...compare(r))
  for (const r of [req([]),req([],0,0),req([0,1],1),req([MAX,MAX],MAX,2,()=>MAX),
      req([1,MAX,1,1],0),req([1,1,2],1),req([1,1,1,0],1),req([MAX,0,MAX,MAX],MAX),
      req([7,1,0,1,7,1],3),req([7,1,7,1,0,1],3),req([5,4,7,2],6,3,k=>k===5?1:7),
      req([5,4,7,2],6,3,k=>k===5?1:null),req([5,4,7,2],6,1,k=>k===5?1:null),
      req([7,1,1,1],2,3,()=>null),{...sample,control:4401},{...sample,control:4399},
      {...sample,accept:false},req(Array(514).fill(1),257),req(Array(511).fill(1),255),
      req([...batches.grouped.batch.slice(0,-1),0],255),req(batches.distinct.batch,256,256),
      req(batches.grouped.batch,256,3,()=>100),
      req([1,1,2,1,3,1,3,0],3),req([1,1,2,1,3,MAX,3,1],2)]) compare(r)
  for (let calls=0; calls<=3; ++calls) compare({...sample,calls})
  for (const r of [sample,batches.distinct]) for (let i=0; i<3; ++i) compare(r,i)
  let seed = 401
  function random(n) {
    seed = (Math.imul(1664525,seed) + 1013904223) >>> 0
    return Math.floor(seed/2**32*n)
  }
  for (let i=0; i<100; ++i) {
    const batch = [], m = [1,2,3,8,31,32,33,64,128,255,256][random(11)]
    let sum=0
    for (let j=0; j<m; ++j) {
      const v = 1 + random(400)
      batch.push([0,MAX,7,39,71,103,135,167][random(8)],v)
      sum += v
    }
    compare(req(batch,sum,i%2?random(10):257,k=>i%2 && k===71?null:MAX,random(2)===1))
  }
  console.log(tests,'requests agreed in original and metered guests')
}
if (process.argv.length > 2) {
  const [task,kind] = process.argv.slice(2)
  assert(['payments','devices'].includes(task) && variants.includes(kind))
  console.log(program(task === 'payments',kind).provider)
} else for (const pay of [true,false]) {
  const dir = mkdtempSync(join(here,'trial-'))
  try { check(dir,pay) } finally { rmSync(dir,{recursive:true}) }
}
