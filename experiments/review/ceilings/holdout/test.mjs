// Run the original bytes and, given an array of ceilings, a metered copy.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {pathToFileURL} from 'node:url'
import {metered} from '../../policy-control/meter.mjs'
import {capacity, MAX, requests} from './cases.mjs'

function instance(task,bytes,track) {
  const frame = task === 'frame'
  let current, attempts
  function publish(ptr,count) {
    ++attempts
    assert.equal(attempts,1,'repeated publication')
    assert(current.calls && current.out,'unexpected publication')
    assert.equal(count,current.out.length,'payload length')
    const payload = new DataView(e.memory.buffer,ptr >>> 0,count*4)
    for (let i = 0; i < count; ++i) {
      const word = payload.getUint32(i*4,true)
      if (word !== current.out[i]) assert.equal(word,current.out[i],'payload word ' + i)
    }
    return current.reply
  }
  const module = new WebAssembly.Module(bytes)
  assert.deepEqual(WebAssembly.Module.imports(module),
    [{module:'host',name:'publish',kind:'function'}])
  const e = new WebAssembly.Instance(module,{host:{publish}}).exports
  assert.equal(e.memory.buffer.byteLength,65536)
  assert.throws(() => e.memory.grow(1),RangeError)
  assert.equal(e.run.length,frame ? 5 : 7)
  const input = new DataView(e.memory.buffer,e.input(),4*(frame ? 4096 : 9600+128))
  return (r,status,limit) => {
    current = r
    attempts = 0
    // As in the application, a denied call gets lengths and grants only.
    if (r.words) {
      for (let i = 0; i < r.n; ++i) input.setUint32(i*4,r.words[i],true)
      for (let i = 0; i < r.h; ++i) input.setUint32((9600+i)*4,r.holds[i],true)
    }
    if (track) {
      e.fuel.value = limit
      e.access.value = 0
    }
    let actual
    try {
      actual = e.run(r.n,...r.grant,r.calls,r.h,r.level)
    } catch (err) {
      if (track && err instanceof WebAssembly.RuntimeError && e.fuel.value === 0)
        throw Error('exhausted ' + limit + ' ticks after ' + attempts + ' publications')
      throw err
    }
    assert.equal(actual,status,'status')
    assert.equal(attempts,+(status >= 3),'publication count')
    if (r.words) {
      const data = frame ? r.words : r.holds
      const offset = frame ? 0 : 9600
      for (let i = 0; i < data.length; ++i) {
        if (input.getUint32((offset+i)*4,true) !== data[i])
          throw Error('changed read-only word ' + i)
      }
    }
    if (track) {
      if (!r.words) assert.equal(e.access.value,0,'linear memory access on denial')
      const ticks = limit - (e.fuel.value >>> 0)
      assert(ticks > 0 && ticks <= limit)
      return ticks
    }
  }
}

export function replay(task,bytes,limits = null) {
  assert(Object.hasOwn(capacity,task),'expected frame or warehouse')
  const max = capacity[task]
  if (limits !== null) {
    assert(Array.isArray(limits) && limits.length === max+1,'expected one ceiling per n')
    for (const [n,x] of limits.entries())
      assert(Number.isInteger(x) && x >= 0 && x <= MAX,'bad ceiling at n=' + n)
  }
  const bare = instance(task,bytes,false)
  const count = limits && instance(task,metered(bytes,{memory:true}),true)
  const stats = {samples:0,denials:0,oversize:0,statuses:[0,0,0,0,0]}
  if (count) Object.assign(stats,{metered:0,largest:0,maxFraction:0})
  let i = 0
  for (const r of requests(task)) {
    const status = !r.words ? 0 : r.out === null ? 1 : !r.calls ? 2 : !r.reply ? 3 : 4
    try {
      if (count && r.n <= max) {
        const limit = limits[r.n], ticks = count(r,status,limit)
        stats.metered++
        stats.largest = Math.max(stats.largest,ticks)
        stats.maxFraction = Math.max(stats.maxFraction,ticks/limit)
      }
      bare(r,status)
    } catch (err) {
      throw Error(task + ' case ' + i + ' n=' + r.n + ' h=' + r.h + ' ' + err.message)
    }
    if (r.n > max) stats.oversize++
    else if (status === 0) stats.denials++
    else stats.samples++
    stats.statuses[status]++
    ++i
  }
  return stats
}

if (process.argv[1] && pathToFileURL(process.argv[1]).href === import.meta.url) {
  if (![4,5].includes(process.argv.length))
    throw Error('usage: node test.mjs frame|warehouse guest.wasm [limits.json]')
  const [, , task, file, table] = process.argv
  const limits = table ? JSON.parse(readFileSync(table,'utf8')) : null
  if (table) assert(Array.isArray(limits),'expected a JSON array')
  console.log(JSON.stringify(replay(task,readFileSync(file),limits)))
}
