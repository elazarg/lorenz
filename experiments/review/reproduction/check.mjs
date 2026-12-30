// Run only on reviewed submissions in the unpacked release.
import assert from 'node:assert/strict'
import {execFileSync} from 'node:child_process'
import {mkdtempSync, readFileSync, rmSync} from 'node:fs'
import {tmpdir} from 'node:os'
import {join, resolve} from 'node:path'
import {pathToFileURL} from 'node:url'
import {isDeepStrictEqual} from 'node:util'

const [folder, task, version] = process.argv.slice(2)
if (!folder || !['feed','client'].includes(task) || !['first','final'].includes(version))
  throw Error('usage: node check.mjs DIRECTORY feed|client first|final')
process.chdir(folder)
process.env.LORENZ = resolve('lorenz')
const local = file => pathToFileURL(resolve(file)).href
const prediction = JSON.parse(readFileSync('prediction.json', 'utf8'))
const expected = task === 'feed' ? {
  maxOutputWords:8192, endByte:65536, cellsAt12:15, sent:[33554688,33554688], spentAfterBadTail:0
} : {
  provider:'fast', audit:[99,7,100,0,1,20,1], spent:5, missingSpent:3, refusedAudit:[99], noneFits:true
}
const mistakes = Object.keys(expected).filter(k => !isDeepStrictEqual(prediction[k], expected[k]))
const scores = {task,version,correct:Object.keys(expected).length - mistakes.length,mistakes,
  extra:Object.keys(prediction).filter(k => !Object.hasOwn(expected,k)),cases:0,passed:0}
const failed = []
async function check(label, test) {
  scores.cases++
  try { await test(); scores.passed++ }
  catch (e) { if (failed.length < 3) failed.push({label,error:String(e).slice(0,250)}) }
}

// Reading the bytes as unsigned little-endian values avoids relying on
// the shift and mask sequence chosen by a Lorenz implementation.
function readings(xs, threshold) {
  if (xs.length % 4) return null
  const buf = Buffer.from(xs), out = []
  for (let i=0; i<buf.length; i+=4) {
    const lane = buf[i], flags = buf[i+1]
    if (lane < 1 || lane > 64 || flags > 3) return null
    const value = buf.readUInt16LE(i+2) * (flags >= 2 ? 4 : 1)
    if (flags % 2 && value >= threshold) out.push(lane * 16777216 + value)
  }
  return out
}

function* packets() {
  for (const flags of [0,1,2,3,4,255]) {
    for (const lane of [0,1,64,65]) yield [[lane,flags,255,255],0]
  }
  for (const edge of [0,1,65535,65536,262140,262141,0xffffffff])
    yield [[64,3,255,255, 1,1,255,255, 1,1,0,0, 1,2,255,255],edge]
  const peak = Array.from({length:8192}, () => [64,3,255,255]).flat()
  yield [[],0]
  yield [peak,262140]
  yield [peak.slice(0,-1),1]
  yield [peak.with(-3,4),0]
  yield [peak.with(-4,0),0xffffffff]
  let seed = 0x53af292c
  const random = n => ((seed = (Math.imul(seed,1664525) + 1013904223) >>> 0) >>> 8) % n
  for (let i=0; i<128; ++i) {
    const n = 1+random(24)
    const xs = Array.from({length:n}, () => [1+random(64),random(4),random(256),random(256)]).flat()
    switch (i % 8) {
      case 0: xs[4*random(n)] = 0; break
      case 1: xs[4*random(n)+1] = 4+random(252); break
      case 2: xs.push(...[1,1,2].slice(0,1+random(3))); break
      case 3: xs[0] = 65+random(191); break
    }
    yield [xs,random(100000)]
  }
}

async function feed() {
  const {loadCertified} = await import(local('tools/plugin.mjs'))
  const dir = mkdtempSync(join(tmpdir(),'lorenz-feed-'))
  const src = version === 'first' ? 'first.lor' : 'feed.lor'
  const flags = ['--byte-input','--pages','1']
  try {
    const out = join(dir,'feed.wasm')
    execFileSync('./lorenz', ['compile',src,out,...flags], {stdio:'pipe'})
    const bytes = readFileSync(out)
    const cache = new Map()
    let index = 0
    for (const [xs,t] of packets()) {
      const n = xs.length
      if (!cache.has(n)) cache.set(n,loadCertified(bytes, src, [n], flags))
      const run = cache.get(n)
      const {steps,cells,frames} = run.quote.source
      if (n === 32768) scores.peak = {steps,cells,frames,bytes:bytes.length,ops:run.quote.guest.ops}
      const result = readings(xs,t)
      for (const mode of ['accept','refuse','zero','steps',cells ? 'cells' : 'frames']) {
        await check([index,n,t,mode], () => {
          const offers = []
          const c = Number(mode !== 'zero')
          const deny = mode === 'steps' || mode === 'cells' || mode === 'frames'
          const args = [steps-Number(mode === 'steps'),cells-Number(mode === 'cells'),frames-Number(mode === 'frames'),c,t]
          const r = run(xs,args,a => {offers.push([...a]); return mode !== 'refuse'})
          const status = deny ? 0 : result === null ? 1 : !c ? 2 : mode === 'refuse' ? 3 : 4
          const spent = Number(status === 3 || status === 4)
          assert.deepEqual([r.status,r.spent,r.remaining],[status,spent,c-spent])
          assert.deepEqual(offers,spent ? [result] : [])
        })
      }
      ++index
    }
  } finally { rmSync(dir,{recursive:true,force:true}) }
}

async function client() {
  const {dispatch} = await import(local(version === 'first' ? 'first.mjs' : 'client.mjs'))
  const {quoteBatch} = await import(local('experiments/review/batch/budget.mjs'))
  const budget = {source:{steps:6000000,cells:30000,frames:1},
    owner:{steps:200000,cells:30000,frames:2},calls:300,guestOps:12000000}
  const report = [8,110,7,6,100,1]
  const normal = [8,70,6,100,8,40]
  async function run(label, {prior=[173,200],length=6,bytes=normal,target={},grant=budget,
      control=210,limits=[[8,117],[6,101]],provider='rows',reason='accepted',
      output=report,spent=5}={}) {
    await check(label, () => {
      const args = structuredClone({length,audit:prior,grant,target})
      const offers = []
      let reads = 0
      const get = () => { reads++; return {bytes:bytes.slice(),control,limits:new Map(limits)} }
      const send = xs => { offers.push([...xs]); return reason !== 'refused' }
      const call = () => dispatch(args,get,send)
      if (provider === null) assert.equal(call(),null)
      else if (reason === 'mismatch') assert.throws(call,RangeError)
      else assert.deepEqual(call(),{
        provider,reason,spent,audit:reason === 'accepted' ? [...prior,...output] : prior
      })
      assert.equal(reads,Number(provider !== null))
      assert.deepEqual(offers,provider && ['accepted','refused'].includes(reason) ? [output] : [])
      assert.deepEqual(args,{length,audit:prior,grant,target})
    })
  }
  await run('unrestricted')
  await run('depth', {target:{control:8},provider:'fast'})
  await run('small', {target:{bytes:881},provider:'original'})
  await run('locals', {target:{locals:31},provider:'fast'})
  await run('per-image cap', {target:{ops:3396780}})
  await run('one op short', {target:{ops:3396779},provider:null})
  await run('combined caps', {target:{bytes:893,ops:8000000},provider:null})
  await run('missing first', {limits:[[6,101]],reason:'missing',spent:2})
  await run('missing last', {limits:[[8,117]],reason:'missing',spent:3})
  await run('bad total', {control:209,reason:'invalid',spent:1})
  await run('insufficient', {limits:[[8,109],[6,101]],reason:'invalid',spent:3})
  await run('truncated', {bytes:normal.with(-1,128),reason:'invalid',spent:0})
  await run('refused', {target:{control:7},provider:'original',reason:'refused'})
  await run('overflow', {prior:Array(4091).fill(3),reason:'overflow',spent:4})
  await run('filled', {prior:Array(4090).fill(3)})
  await run('too long', {length:5,reason:'mismatch'})
  await run('too short', {length:7,reason:'mismatch'})
  const empty = {length:0,bytes:[],control:0,prior:[],spent:3,output:[]}
  await run('tie', {...empty,provider:'fast'})
  await run('empty step cap', {...empty,grant:{...budget,source:{...budget.source,steps:220}}})
  await run('incompatible minima', {...empty,provider:null,
    grant:{...budget,guestOps:559,source:{...budget.source,steps:220}}})
  const exact = quoteBatch(6,2,'rows')
  await run('exact', {grant:exact})
  for (const k of ['source','owner']) {
    for (const field of ['steps','cells','frames']) {
      const grant = structuredClone(exact)
      grant[k][field]--
      await run(k+'.'+field,{grant,provider:null})
    }
  }
  for (const k of ['calls','guestOps'])
    await run(k,{grant:{...exact,[k]:exact[k]-1},provider:null})
}

try {
  await (task === 'feed' ? feed() : client())
} catch (e) {
  scores.error = String(e).slice(0,400)
}
console.log(JSON.stringify({...scores,failed}))
if (scores.error || !scores.cases || failed.length) process.exitCode = 1
