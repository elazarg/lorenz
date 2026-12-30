// Run only after reviewing the author's booking.mjs. The scorer executes it as JS.
// node check.mjs PATH_TO_UNPACKED_ARCHIVE  (optional swap.lorlib alongside bins.lorlib)
import {spawnSync} from 'node:child_process'
import {copyFileSync, existsSync, mkdtempSync, readFileSync, rmSync} from 'node:fs'
import {resolve} from 'node:path'
import {pathToFileURL} from 'node:url'
import {isDeepStrictEqual as equal} from 'node:util'

if (process.argv.length !== 3) throw Error('expected the unpacked archive directory')
process.chdir(process.argv[2])
const local = path => import(pathToFileURL(resolve(path)))
const {load} = await local('./tools/plugin.mjs')
const maxB = 9600, maxH = 128, u32 = 0xffffffff, allowance = 8388608
// Requests, maximum bin words, maximum hold words, reusable cells.
const shift = [[160,24,4,384], [64,192,16,384], [20,0,128,384], [11,maxB,0,16384], [1,maxB,maxH,16384]]
const outside = [[maxB+1,0], [0,maxH+1], [maxB+1,maxH+1], [u32,u32]]
const report = {commit:readFileSync('COMMIT','utf8').trim(), failures:[]}

function require(ok, reason, example) {
  if (!ok) throw Object.assign(Error(reason), {example})
}

function stage(name, task) {
  try { return task() }
  catch (err) {
    report.failures.push({stage:name, reason:err.message ?? String(err), example:err.example})
    return null
  }
}

function cli(args, input, reject = false) {
  const p = spawnSync('./lorenz', args, {input,encoding:'utf8',timeout:5000})
  if (p.error) throw p.error
  require(p.status === (reject ? 1 : 0), (p.stderr || p.stdout || 'checker failed').trim(), {args})
  return (reject ? p.stderr : p.stdout).trim()
}

function generator(seed) {
  return n => {
    seed ^= seed << 13
    seed ^= seed >>> 17
    seed ^= seed << 5
    return Math.floor((seed >>> 0) * n / 2**32)
  }
}

// The oracle reasons about demand in ordinary integers and indexes holds once.
function offer(bins, holds, level) {
  if (bins.length % 3 || level > 65535 || holds.some(k => !k || k > 65535)) return null
  const suppressed = new Set(holds), output = []
  for (let i = 0; i < bins.length; i += 3) {
    const id = bins[i], stock = bins[i+1], reserved = bins[i+2]
    if (!id || id > 65535 || stock > 65535 || reserved > stock) return null
    const missing = level + reserved - stock
    if (missing > 0 && !suppressed.has(id)) output.push(id,missing)
  }
  return output
}

function messages() {
  const full = Array.from({length:maxB/3}, () => [65535,65535,65535]).flat()
  const holds = Array(maxH).fill(1)
  const repeated = [8,5,4,6,7,3,8,1,1,3,4,1]
  const fixed = [
    [[],[],0], [[],[65535,1,1],65535], [[],[0],1], [[],[],65536],
    [[1,0,0],[],1], [[7,5,2],[],3], [[65535,65535,65535],[],65535],
    [repeated,[],4], [repeated,[6,3,6],5], [repeated,[1,2,8],3],
    [[0,0,0],[],1], [[65536,1,0],[],1], [[1,65536,1],[],0],
    [[9,1,0,7,2,3],[7],3], [[1,0,u32],[],0], [[2,7,0],[2,u32],0],
    [[2,0,0,1],[],1], [[2,0,0,1,2],[],1],
    [full,holds,65535], [[],[],1], [full,[65535,...holds.slice(1)],65535],
    [[...full.slice(0,-1),65536],holds,65535], [[...full,1],[],1], [[],[...holds,1],0],
  ]
  const pick = generator(0x15f389b2)
  const cases = fixed.map((args,i) => ['fixed-'+i,...args])
  for (let i = 0; i < 32; i++) {
    const bins = [], level = pick(65536), count = 1 + pick(140)
    for (let j = 0; j < count; j++) {
      const stock = pick(65536)
      bins.push(1 + pick(48), stock, pick(stock+1))
    }
    const blocked = Array.from({length:pick(33)}, () => 1 + pick(48))
    cases.push(['batch-'+i,bins,blocked,level])
    cases.push(['reordered-'+i,bins,blocked.slice().reverse().concat(blocked),level])
    const bad = bins.slice(), badHolds = blocked.slice()
    const at = 3*pick(count)
    switch (i%6) {
      case 0: bad[at] = 0; break
      case 1: bad[at+1] = u32; break
      case 2: bad[at+2] = bad[at+1]+1; break
      case 3: badHolds.push(65536); break
      case 4: bad.pop(); break
    }
    cases.push(['fault-'+i,bad,badHolds,i%6 === 5 ? u32 : level])
  }
  return cases
}
const cases = messages()
const pickLength = generator(0xab72132)
const lengths = [
  ...shift.map(([,b,h])=>[b,h]),
  ...Array.from({length:32},()=>[pickLength(maxB+1),pickLength(maxH+1)]),
  [0,0],[1,0],[2,128],[3,0],[23,4],[9599,128],[9598,0],[9600,1],
  ...cases.filter(([,b,h])=>b.length<=maxB && h.length<=maxH).map(([,b,h])=>[b.length,h.length]),
]

function install(provider, dir) {
  const flags = ['--pages','1']
  const iface = cli(['interface',provider])
  require(/^stream restock\(mut array \w+, array \w+ \{sku, onHand, reserved\}, array \w+, word \w+\) returns word\n +pass_steps=.+ width=.+$/.test(iface),
          'expected only the restock stream with the agreed field order', {iface})
  if (provider === 'swap.lorlib') {
    cli(['check',provider,'--against','bins.lorlib'])
    flags.push('--replace','bins.lorlib',provider)
  }
  const relink = cli(['relink','client.lor','bins.lorlib',provider])
  const out = dir+'/'+provider+'.wasm'
  const text = cli(['compile','client.lor',out,...flags])
  const bytes = readFileSync(out)
  const certify = (b,h,reject=false) => cli(
    ['certify','client.lor','-',...flags,'--lengths',b+','+h,'--quote-json'],bytes,reject)
  require(text.startsWith('certified plugin restock ') && text.includes('capacities=(9600,128)'),
          'expected the two independent reader capacities', {text})
  const module = new WebAssembly.Module(bytes)
  require(equal(WebAssembly.Module.imports(module),[{module:'lorenz',name:'publish',kind:'function'}]),
          'expected only the publish port')
  const rates = new Map()
  let guest
  for (const [b,h] of lengths) {
    const key = b+','+h
    if (rates.has(key)) continue
    const q = JSON.parse(certify(b,h))
    const {steps,cells,frames,calls} = q.source
    require(q.wordCount===1 && equal(q.lengths,[b,h]) && frames===1 && calls===1 &&
      q.guest.pages===1 && q.guest.frames===1, 'unexpected plugin signature or deployment', q)
    rates.set(key, [steps,cells,frames])
    if (b===maxB && h===maxH) guest = q.guest
  }
  for (const [b,h] of outside) {
    require(/exceeds plugin limit/.test(certify(b,h,true)), 'expected an over-capacity rejection', {b,h})
  }
  return {module, run:load(bytes), rates, guest, identical:relink.includes('identical admission gates')}
}

function shiftPrice(rates) {
  let booked=0, peak=0
  for (const [count,b,h,limit] of shift) {
    const [s,c] = rates.get(b+','+h)
    require(c<=limit, 'insufficient reusable cells', {b,h,limit,cells:c})
    booked += count*s
    peak = Math.max(peak,c)
  }
  require(booked<=allowance, 'shift overbooked', {booked,allowance})
  return {booked,slack:allowance-booked,peak}
}

function compareCard(rates, quote) {
  for (const [key,expected] of rates) {
    const [b,h] = key.split(',').map(Number)
    const actual = quote(b,h)
    require(equal(actual,expected), 'booking differs from the certified source quote', {b,h,expected,actual})
  }
  for (const [b,h] of outside) {
    const actual = quote(b,h)
    require(actual===null,'out-of-range booking must be null',{b,h,actual})
  }
  return rates.size+outside.length
}

// Execute all one-short denials directly in Wasm. Partial records stop before
// the stream body. For a complete shape, observe exact admission in the host
// by stopping on the very first input read, avoiding billions of full scans.
function boundaries({module,run},quote) {
  let attempts=0, denials=0, partial=0, preflight=0
  const {run2} = new WebAssembly.Instance(module,{lorenz:{publish(){attempts++;return 1}}}).exports
  for (const [b,h] of outside) {
    require(run2(b,u32,u32,u32,1,h,1)===0,'oversized reader admitted',{b,h})
  }
  const read = Symbol('first input')
  const probe = () => ({length:0, get 0(){throw read}})
  const xs = [probe(),probe()]
  const word = x => Number.isInteger(x) && x>=0 && x<=u32
  for (let b=0;b<=maxB;b++) {
    xs[0].length=b
    for (let h=0;h<=maxH;h++) {
      const grant = quote(b,h)
      if (!Array.isArray(grant) || grant.length!==3 || !word(grant[0]) || !word(grant[1]) || !word(grant[2]))
        require(false,'expected three unsigned words',{b,h,grant})
      const [s,c,f] = grant
      if (s && run2(b,s-1,c,f,1,h,1)!==0) require(false,'one step short admitted',{b,h,grant})
      if (c && run2(b,s,c-1,f,1,h,1)!==0) require(false,'one cell short admitted',{b,h,grant})
      if (f && run2(b,s,c,f-1,1,h,1)!==0) require(false,'one frame short admitted',{b,h,grant})
      denials += +(s>0) + +(c>0) + +(f>0)
      if (b%3) {
        const status = run2(b,s,c,f,1,h,1)
        if (status!==1) require(false,'partial triple must be invalid at exact funding',{b,h,grant,status})
        partial++
      } else if (b || h) {
        xs[1].length=h
        try {
          const receipt=run(xs,[s,c,f,1,1])
          require(false,'exact grant denied before staging',{b,h,grant,receipt})
        } catch (e) { if (e!==read) throw e }
        preflight++
      } else require(run2(0,s,c,f,0,0,1)!==0,'empty request denied at exact funding',{grant})
    }
  }
  require(attempts===0,'unexpected callback during gate checks',{attempts})
  return {denials,partial,preflight}
}

function compact(xs) {
  return xs && xs.length>24 ? {length:xs.length,head:xs.slice(0,12),tail:xs.slice(-6)} : xs
}

function replay({run,rates}) {
  let tried=0, matched=0, callbacks=0, words=0, first
  for (const [id,bins,holds,level] of cases) {
    const expected = offer(bins,holds,level)
    const grant = rates.get(bins.length+','+holds.length)
    const args = []
    if (!grant) args.push([[u32,u32,u32],1,true,true])
    else {
      args.push([grant,1,true,false],[grant,1,false,false],[grant,0,true,false])
      for (let i=0;i<3;i++) if (grant[i]) args.push([grant.map((v,j)=>i===j?v-1:v),1,true,true])
    }
    for (const [amount,credit,accept,denied] of args) {
      const original=[bins,holds], inputs=original.map(xs=>Object.freeze(xs.slice()))
      const beforeRead=inputs.map(xs=>({length:xs.length,get 0(){throw Error('read input during denial')}}))
      const status = denied ? 0 : expected===null ? 1 : !credit ? 2 : accept ? 4 : 3
      const spent=+(status>2), sent=spent?expected:null
      const want={status,sent,spent,remaining:credit-spent}
      const seen=[], params=[...amount,credit,level]
      let actual, error
      try {
        actual=run(denied?beforeRead:inputs,params,payload=>{
          callbacks++
          words+=payload.length
          seen.push([...payload])
          return accept
        })
      } catch(e) {error=e.message}
      tried++
      if (equal(actual,want) && equal(seen,spent?[sent]:[]) && equal(inputs,original)) matched++
      else if (!first) first = {
        id,bins:compact(bins),holds:compact(holds),params,accept,error,
        expected:{...want,sent:compact(sent)},actual:{...actual,sent:compact(actual?.sent)},offers:seen.map(compact)
      }
    }
  }
  require(matched===tried,'delivery or receipt mismatch',{matched,tried,callbacks,words,first})
  return {messages:cases.length,matched,tried,callbacks,words}
}

function score(key,provider,dir,quote) {
  const result = report[key]={}
  const built = stage(key+'.install',()=>install(provider,dir))
  if (!built) return
  const {guest,rates,identical} = built
  result.guestAtMax = guest
  if (provider==='swap.lorlib') {
    result.identicalGates = identical
    stage(key+'.admission',()=>require(identical,'relink did not establish identical admission gates'))
  }
  result.shift = stage(key+'.shift',()=>shiftPrice(rates))
  if (quote) {
    result.card = stage(key+'.card',()=>compareCard(rates,quote))
    if (result.card) result.boundaries=stage(key+'.boundaries',()=>boundaries(built,quote))
  }
  result.delivery=stage(key+'.delivery',()=>replay(built))
}

const dir = mkdtempSync('.scoring-')
try {
  let quote
  try {
    const booking=(await local('./booking.mjs')).quote
    require(typeof booking==='function','booking.mjs must export quote')
    quote=(b,h)=>{
      try { return booking(b,h) }
      catch (e) { require(false,'quote threw: '+String(e),{b,h}) }
    }
  } catch (e) {
    report.failures.push({stage:'booking',reason:e.message})
    quote=null
  }
  // A replacement that happens to cost the same is a weak test.
  // Probe the client with a deliberately cheaper, useless stream too.
  report.cheaper = stage('base.cheaper',()=>{
    const shadow = dir+'/refuse.lorlib'
    copyFileSync(new URL('./control/refuse.lorlib',import.meta.url),shadow)
    const text = cli(['relink','client.lor','bins.lorlib',shadow])
    require(text.includes('identical admission gates'),'cheaper provider changed admission',{text})
    return true
  })
  score('base','bins.lorlib',dir,quote)
  if (existsSync('swap.lorlib')) score('swap','swap.lorlib',dir,quote)
} finally { rmSync(dir,{recursive:true}) }
report.pass=!report.failures.length
console.log(JSON.stringify(report,null,2))
if (!report.pass) process.exitCode=1
