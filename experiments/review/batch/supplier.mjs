// Run with LORENZ set. This supplier is a calibration example for the
// installer. Its source and both binaries stay outside the fixed list.
import assert from 'node:assert/strict'
import {execFileSync} from 'node:child_process'
import {mkdtempSync, readFileSync, rmSync, writeFileSync} from 'node:fs'
import {tmpdir} from 'node:os'
import {join} from 'node:path'
import {fileURLToPath} from 'node:url'
import {loadCertified} from '../../../tools/plugin.mjs'
import {installSupplier, openFunded, quoteBatch} from './budget.mjs'
import {compileChecked} from './deploy.mjs'
import {openBatch} from './driver.mjs'

const here = fileURLToPath(new URL('.',import.meta.url))
const examples = join(here,'../../../examples/plugins')
const client = join(examples,'allowance-rows.lor')
const original = join(examples,'allowance-rows.lorlib')
const sample = readFileSync(join(here,'supplier.lorlib'),'utf8')
const batch = [501,2500,733,1200,501,700]
const report = [501,3200,300,733,1200,0]
const request = {bytes:Buffer.from('f503c413dd05b009f503bc05','hex'), control:4400,
  limits:new Map([[501,3500],[733,1200]])}
const run = (...args) => execFileSync(process.env.LORENZ || 'lorenz',args,{stdio:'pipe'})

function install(dir) {
  const file = join(dir,'outside.lorlib')
  writeFileSync(file,sample)
  const against = path => ['--replace',original,path,'--fit','--pages','1']
  function compile(name,src,...flags) {
    const dest = join(dir,name + '.wasm')
    run('compile',src,dest,...flags)
    return readFileSync(dest)
  }
  assert.throws(() => run('check',file,'--against',original), /pass price unproved/)
  const fast = compile('optimized',client,...against(file),'--same')
  const slow = compile('baseline',client,...against(file),'--same','--baseline')
  const rows = compileChecked('rows',client,[]).bytes
  assert.notDeepEqual(fast,rows)
  assert.notDeepEqual(slow,fast)
  const optimized = installSupplier(file,fast,{ops:3400000})
  const baseline = installSupplier(file,slow,{locals:31})
  assert.equal(readFileSync(file,'utf8'),sample)
  assert.throws(() => installSupplier(file,rows),/invalid Lorenz WebAssembly/)
  assert.throws(() => installSupplier(file,slow,{ops:3400000}),/exceeds target limits/)
  for (const key of ['ops','bytes','pages','control','locals','stack']) {
    const limit = optimized.guest[key]-1
    assert.throws(() => installSupplier(file,fast,{[key]:limit}),/exceeds target limits/)
  }
  assert.throws(() => installSupplier(file,fast,{page:1}),/invalid policy limit/)
  assert.throws(() => installSupplier(file,fast,{ops:NaN}),/invalid policy limit/)
  assert.throws(() => installSupplier(file,fast,Object.create({ops:1})),/expected policy limits/)

  // Compile actual proposals under the price check alone. Each has a
  // concrete bad receipt despite fitting. Then require the strict check.
  function variant(name,from,to) {
    const path = join(dir,name + '.lorlib')
    assert.ok(sample.includes(from))
    writeFileSync(path,sample.replace(from,to))
    return path
  }
  function propose(name,from,to) {
    const path = variant(name,from,to)
    const bytes = compile(name,client,...against(path))
    const call = loadCertified(bytes,client,[6],against(path))
    const {steps,cells,frames,calls} = call.quote.source
    const receipt = call(batch,[steps,cells,frames,calls,request.control],
      {limits:key => request.limits.get(key),publish:() => true})
    return {path,bytes,receipt,call}
  }
  for (const [name,from,to,keys,sent] of [
    ['zero','remaining = request.limit - request.total','remaining = 0',[501,733],[501,3200,0,733,1200,0]],
    ['refuse','return permitted;','return 0;',[501,733],null],
    ['reorder','if pos < index','if pos > index',[733,501],[733,1200,0,501,3200,300]],
    ['repeat','if seen == 0','if 1',[501,733,501],[...report,501,0,3500]]
  ]) {
    const {path,bytes,receipt} = propose(name,from,to)
    assert.deepEqual(receipt.queries.map(q => q.key),keys)
    assert.deepEqual(receipt.sent,sent)
    assert.throws(() => installSupplier(path,bytes), /cannot prove matching offers/)
  }

  // Continue scanning a duplicate even though its sum is discarded.
  // Replay one short input family. Only the compiler can certify the swap.
  const full = propose('scan','set seen = 1; break;', 'set seen = 1;')
  const usual = loadCertified(fast,client,[6],[...against(file),'--same'])
  const {steps,cells,frames} = usual.quote.source
  const host = {limits:key => key === 2 ? null : 9,publish:() => true}
  for (let i = 0; i < 27; ++i) {
    const words = [i%3,1,Math.floor(i/3)%3,2,Math.floor(i/9),3]
    for (let calls = 0; calls <= 4; ++calls) {
      const args = [steps,cells,frames,calls,6]
      assert.deepEqual(full.call(words,args,host),usual(words,args,host))
    }
  }
  let fullScan = 'proved'
  try { installSupplier(full.path,full.bytes) } catch (e) {
    assert.match(e.message,/cannot prove matching offers/)
    fullScan = 'unproved'
  }
  // One extra step at zero length, even though the module compiles
  // on its own. Slots has a separate proof and a higher advertised rate.
  const expensive = variant('extra','let ok = 1;','let ok = !0;')
  const standalone = join(dir,'extra.lor')
  writeFileSync(standalone,readFileSync(client,'utf8').replace('allowance-rows.lorlib','extra.lorlib'))
  const extra = compile('extra',standalone)
  assert.throws(() => installSupplier(expensive,extra),/pass price unproved/)
  const slots = join(examples,'allowance-slots.lorlib')
  const image = compile('slots',join(examples,'allowance.lor'),'--replace',join(examples,'allowance.lorlib'),slots)
  assert.throws(() => installSupplier(slots,image),/pass price unproved/)

  const model = execFileSync(process.execPath,[join(here,'check.mjs'),'--supplier',file,
    join(dir,'optimized.wasm')],{encoding:'utf8'})
  assert.match(model,/"total":173/)
  // Drop the caller's copies. The test below makes new workers without
  // the checker or any submitted file, on previously unseen lengths.
  fast.fill(0)
  slow.fill(0)
  return {optimized,baseline,fullScan}
}

const dir = mkdtempSync(join(tmpdir(),'lorenz-supplier-'))
const {optimized,baseline,fullScan} = (() => {
  try { return install(dir) } finally { rmSync(dir,{recursive:true,force:true}) }
})()
process.env.LORENZ = join(dir,'unavailable')
assert.throws(() => openFunded([],{...optimized}),/unknown policy provider/)

// Compute the request ceiling independently of the compiled quote,
// including the drop to decoder-only above 512 five-byte words.
function verify(policy) {
  const sweep = openFunded([],policy)
  let peak = 0
  for (let b = 0; b <= 13104; ++b) {
    const q = quoteBatch(b,3,policy), pairs = Math.floor(Math.min(b,512)/2)
    if (b <= 512) {
      const {source,guest} = policy.price(b)
      assert.equal(source.calls,pairs+1)
      peak = Math.max(peak,guest.ops)
      const limits = new Map([[1,pairs]])
      const r = sweep.run({bytes:Buffer.alloc(b,1),control:pairs,limits},sweep.quote(b))
      assert.equal(r.reason,b%2 ? 'invalid' : 'accepted')
      assert.equal(r.spent,b%2 ? 1 : b ? 4 : 3)
      assert.deepEqual(r.stages[1].guest,guest)
    }
    assert.equal(q.calls,b > 2560 ? 1 : pairs+3)
    assert.equal(q.guestOps,58*b + 49 + (b > 2560 ? 0 : peak + 23*3*pairs + 362))
  }
  const prefix = [9,8,7], worker = openFunded(prefix,policy)
  const quote = worker.quote(12)
  for (const short of ['source.steps','owner.cells','calls','guestOps']) {
    const grant = worker.quote(12), [part,key] = short.split('.')
    if (key) grant[part][key]--
    else grant[part]--
    const guarded = {bytes:{length:12,get 0(){ assert.fail('read unfunded bytes') }},
      get limits(){ assert.fail('read unfunded limits') }}
    assert.equal(worker.run(guarded,grant).short,short)
  }
  const capture = {}, raw = openBatch(prefix,capture,policy)
  const quota = raw.run({...request,calls:2})
  assert.deepEqual([quota.reason,quota.spent,quota.queries],['quota',2,[{key:501,value:3500}]])
  const grant = worker.quote(4)
  grant.owner = {steps:47,cells:20,frames:2}
  const space = worker.respond({bytes:[7,30,1,90], control:120, limits:new Map([[7,200],[1,100]])},grant)
  assert.deepEqual([space.reason,space.withheld,space.spent],['space',1,5])
  const refused = worker.run(request,quote,() => false)
  assert.deepEqual([refused.reason,refused.spent,worker.read()],['refused',5,prefix])
  const result = worker.run(request,quote)
  assert.deepEqual([result.reason,result.spent,worker.read()],['accepted',5,[...prefix,...report]])
  assert.deepEqual(result.queries,[{key:501,value:3500},{key:733,value:1200}])
  return {bill:policy.guest, reserved:quote.guestOps, stages:result.reserved.guestOps,
    calls:quote.calls, spent:result.spent}
}
const a = verify(optimized), b = verify(baseline)
assert.deepEqual([a.reserved,a.stages,b.reserved,b.stages],[4801,2512,4924,2566])
console.log(JSON.stringify({optimized:a,baseline:b,fullScan,model:173}))

// Checkout-only diagnostic. Count a separately instrumented copy of the
// installed policy with the actual handoffs and grants of the worker.
if (process.argv.includes('--meter')) {
  const {metered} = await import('../policy-control/meter.mjs')
  const capture = {}, worker = openBatch([],capture,optimized)
  const bytes = Buffer.from(capture.images.allowance.bytes,'base64')
  let queries, sent, limits
  const e = new WebAssembly.Instance(new WebAssembly.Module(metered(bytes)),{lorenz:{
    limits(key) {
      const value = limits.get(key >>> 0)
      queries.push({key:key >>> 0,value})
      return [value,1]
    },
    publish(ptr,n) {
      assert.equal(sent,null)
      const view = new DataView(e.memory.buffer,ptr,4*n)
      sent = Array.from({length:n},(_,i) => view.getUint32(4*i,true))
      return 1
    }
  }}).exports
  function payments(key) {
    const keys = Array.from({length:256},(_,i) => key(i))
    return {bytes:keys.flatMap(k => k < 128 ? [k,1] : [k,1,1]), control:256,
      limits:new Map(keys.map(k => [k,256]))}
  }
  for (const [pattern,input] of Object.entries({sample:request,alternating:payments(i => i%2),
      grouped:payments(i => i >> 7),distinct:payments(i => i)})) {
    const result = worker.run({...input,calls:quoteBatch(input.bytes.length,0,optimized).calls})
    assert.equal(result.reason,'accepted')
    const {grant,guest} = result.stages[1]
    const [words,offer] = capture.packets.splice(0)
    const memory = new DataView(e.memory.buffer)
    words.forEach((x,i) => memory.setUint32(4*i,x,true))
    queries = []
    sent = null
    limits = input.limits
    e.fuel.value = guest.ops
    const status = e.run(words.length,grant.steps,grant.cells,grant.frames,grant.calls,input.control)
    assert.deepEqual([status,queries,sent],[4,result.queries,offer])
    console.log(JSON.stringify({pattern,policyCeiling:guest.ops,count:guest.ops - e.fuel.value}))
  }
}
