// Compare WABT on the submitted bytes with the existing Node fuel instrument.
import assert from 'node:assert/strict'
import {execFileSync} from 'node:child_process'
import {createHash} from 'node:crypto'
import {mkdtempSync, readFileSync, rmSync} from 'node:fs'
import {tmpdir} from 'node:os'
import {join} from 'node:path'
import {fileURLToPath} from 'node:url'
import {metered} from '../../review/policy-control/meter.mjs'
import {price} from '../../review/suppliers/cases.mjs'
import {grant} from '../../review/ceilings/holdout/cases.mjs'

// The test protocol uses 2 for an interrupted publish and 2^32+1 for an interrupted lookup.
const missing = 2**32, stop = missing + 1
function* trials(task) {
  const payment = task === 'payment', wh = task === 'warehouse'
  const words = payment ? [1,2,3,4,1,1,4,2,7,1,3,1] :
    wh ? [8,5,4,6,7,3,8,1,1,3,4,1] : [42,0,0,7,0,1]
  const holds = wh ? [6,3,6] : []
  function probe(status, xs=words, calls=10, reply=1, limit=5000, short=-1) {
    const n=xs.length, h=holds.length
    const bill = payment ? price(n).slice(0,3) : grant(task,n,h)
    if (short !== -1) --bill[short]
    const args = [n, ...bill, calls]
    if (payment) args.push(11)
    if (wh) args.push(h,5)
    return {status, args, words:status === 0 ? [] : xs, holds:status === 0 ? [] : holds, reply, limit}
  }
  // Each grant field one short, ordinary outcomes and a stop during publication.
  for (let i=0; i<3; ++i) yield probe(0,words,10,1,5000,i)
  yield probe(4)
  yield probe(3,words,10,0)
  yield probe(2,words,0)
  yield probe(null,words,10,2)
  yield probe(1,words.slice(0,-1))
  yield probe(1,[...words.slice(0,-1), wh ? 8 : 0])
  if (payment) {
    yield probe(5,words,10,1,missing)
    yield probe(null,words,10,1,stop)
    yield probe(1,words,10,1,1)
    yield probe(2,words,4)
  } else yield probe(4,wh ? [] : [0,1])
}

function node(bytes, r, track) {
  let status=null
  const events=[], aborted=Symbol(), fuel=100000
  const host = {
    limits(id) {
      events.push(['query',id>>>0])
      if (r.limit===stop) throw aborted
      return BigInt(r.limit)
    },
    publish(addr,n) {
      const payload=new DataView(e.memory.buffer,addr>>>0,n*4)
      events.push(['publish',addr>>>0,...Array.from({length:n},(_,i)=>payload.getUint32(4*i,true))])
      if (r.reply===2) throw aborted
      return r.reply
    }
  }
  const e=new WebAssembly.Instance(new WebAssembly.Module(bytes),{host}).exports
  const view=new DataView(e.memory.buffer,e.input())
  r.words.forEach((v,i)=>view.setUint32(i*4,v,true))
  r.holds.forEach((v,i)=>view.setUint32((9600+i)*4,v,true))
  if (track) e.fuel.value=fuel
  try { status=e.run(...r.args) } catch (err) { if (err!==aborted) throw err }
  assert.equal(status,r.status)
  const out={status,events}
  if (track) Object.assign(out,{ops:fuel-e.fuel.value, access:e.access.value})
  return out
}

// WABT removes block/loop delimiters when it lowers structured control.
// Follow the original listing with the actual conditions from its trace.
function listing(bytes) {
  const text=execFileSync('wasm-objdump',['-d','-'],{input:bytes,encoding:'utf8'})
  const body=text.split(' <run>:\n')[1]
  const code=[], labels=[]
  for (const line of body.trimEnd().split('\n')) {
    const [op,arg]=line.split('|')[1].trim().split(' ')
    if (op.startsWith('local[')) continue
    const inst={op}
    code.push(inst)
    if (op==='loop' || op==='block') labels.push(inst)
    if (op==='loop') inst.dest=code.length
    if (op==='end' && labels.length) labels.pop().dest ??= code.length
    if (op==='br' || op==='br_if') inst.target=labels.at(-1-Number(arg))
  }
  assert.equal(labels.length,0)
  assert.equal(code.pop().op,'end')
  return code
}

function replay(runner,bytes,code,r,seen) {
  const input=[bytes.length,...bytes,r.limit,r.reply,r.words.length,...r.words,
    r.holds.length,...r.holds,...r.args].join(' ')
  const log=execFileSync(runner,[],{input,encoding:'utf8',timeout:5000}).trim().split('\n')
  const status=JSON.parse(log.pop().match(/^result (null|\d+)$/)[1]), events=[]
  let pc=0, ops=0, access=0, jump=false, returned=false
  for (const line of log) {
    assert(!returned)
    if (/^(query|publish)\b/.test(line)) {
      assert.equal(code[pc-1].op,'call')
      const [name,...args]=line.split(' ')
      events.push([name,...args.map(Number)])
      continue
    }
    const actual=line.match(/^#0\.\s*\d+: V:\d+\s*\| (\S+)/)[1]
    if (actual==='alloca' || actual==='drop_keep') continue
    // br_if lowers to br_unless followed by a jump only when taken.
    if (jump) {
      assert.equal(actual,'br')
      jump=false
      continue
    }
    while (['end','block','loop'].includes(code[pc]?.op)) {
      if (code[pc++].op!=='end') ++ops
    }
    // A fall-through return is implicit. An explicit return below costs one.
    if (pc===code.length) {
      assert.equal(actual,'return')
      returned=true
      continue
    }
    const {op,target}=code[pc++]
    assert.equal(actual,op==='call' ? 'call_import' : op==='br_if' ? 'br_unless' : op)
    ++ops
    if (/\.(load|store)/.test(op)) ++access
    if (op==='br_if') jump=Number(line.match(/, (\d+)$/)[1])!==0
    if (op==='br' || jump) {
      if (target.op==='loop') seen.add(target.dest)
      pc=target.dest
    }
    if (op==='return') returned=true
  }
  assert.equal(jump,false)
  assert.equal(returned,status!==null)
  if (!returned) assert.equal(code[pc-1].op,'call')
  return {status,events,ops,access}
}

function test(runner,dir) {
  const rows=readFileSync(new URL('../../review/ceilings/primary.jsonl',import.meta.url),'utf8')
  const hints=JSON.parse(readFileSync(new URL('./hints.json',import.meta.url),'utf8'))
  let count=0, loops=0, instructions=0, interrupted=0, denied=0
  for (const {id,sha256} of rows.trim().split('\n').map(JSON.parse)) {
    const path=join(dir,id+'.wasm')
    const bytes=readFileSync(path)
    assert.equal(createHash('sha256').update(bytes).digest('hex'),sha256)
    const code=listing(bytes), seen=new Set(), image=metered(bytes,{memory:true})
    const task=id.includes('-') ? id.split('-')[0] : 'payment'
    for (const r of trials(task)) {
      try {
        const tracked=node(image,r,true)
        const {status,events,ops}=tracked
        assert.deepEqual(node(bytes,r,false),{status,events})
        assert.deepEqual(replay(runner,bytes,code,r,seen),tracked)
        assert(ops<=hints[sha256].budget)
        if (status===0) {
          assert.equal(tracked.access,0)
          ++denied
        }
        instructions+=ops
        if (status===null) ++interrupted
        ++count
      } catch (error) {
        console.error(id,r)
        throw error
      }
    }
    assert.equal(seen.size,code.filter(i=>i.op==='loop').length)
    assert.equal(seen.size,code.filter(i=>i.target?.op==='loop').length)
    loops+=seen.size
  }
  assert.deepEqual({count,denied,interrupted,loops,instructions},
    {count:144,denied:36,interrupted:20,loops:52,instructions:71347})
  console.log('WABT and Node matched',count,'requests including',interrupted,'interruptions,',
    instructions,'instructions and all',loops,'loop back edges')
}

if (process.argv.length!==3) throw Error('usage: node wabt.mjs WASM_DIR')
const tmp=mkdtempSync(join(tmpdir(),'guest-replay-'))
try {
  const runner=join(tmp,'interp')
  const cpp=fileURLToPath(new URL('interp.cc',import.meta.url))
  execFileSync('c++',['-std=c++17','-O1',cpp,'-lwabt','-o',runner])
  test(runner,process.argv[2])
} finally { rmSync(tmp,{recursive:true,force:true}) }
