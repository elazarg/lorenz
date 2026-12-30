import assert from 'node:assert/strict'
import {metered} from '../policy-control/meter.mjs'
import {MAX, abort, costLimit, model, price, requests, workloads} from './cases.mjs'

// Each guest keeps its dirty memory between calls. A denial gets a
// length and grants only. No payload is staged.
function instance(bytes,c,track) {
  let current, queries, attempts, sent
  const stop = Symbol()
  function limits(key) {
    const k = key >>> 0
    const v = current.lookup(k)
    queries.push([k,v])
    if (v === abort) throw stop
    return c ? BigInt(v ?? 2**32) : [v ?? 0,Number(v !== null)]
  }
  function publish(ptr,n) {
    assert(n >= 0 && n <= 768)
    const view = new DataView(e.memory.buffer,ptr >>> 0,n*4)
    sent = Array.from({length:n},(_,j) => view.getUint32(j*4,true))
    attempts.push(current.reply)
    if (current.reply === abort) throw stop
    return Number(current.reply)
  }
  const module = new WebAssembly.Module(bytes)
  const hosts = {limits,publish}
  const e = new WebAssembly.Instance(module,c ? {host:hosts} : {lorenz:hosts}).exports
  assert.equal(e.memory.buffer.byteLength,65536)
  assert.throws(() => e.memory.grow(1), RangeError)
  assert.equal(e.run.length,6)
  const input = new DataView(e.memory.buffer,c ? e.input() : 0,2048)
  return (n,grant,fuel,r) => {
    current = r
    attempts = []
    queries = []
    sent = null
    if (r) r.batch.forEach((x,i) => input.setUint32(i*4,x,true))
    if (track) {
      assert(Number.isInteger(fuel) && fuel > 0 && fuel <= MAX)
      e.fuel.value = fuel
      e.access.value = 0
    }
    let status = null
    try {
      status = e.run(n,...grant,r?.calls ?? MAX,r?.control ?? MAX)
    } catch (err) {
      if (err !== stop) {
        if (track && err instanceof WebAssembly.RuntimeError && e.fuel.value === 0)
          throw Error('cutoff after ' + queries.length + ' queries and ' + attempts.length + ' publications')
        throw err
      }
    }
    const ticks = track && fuel - (e.fuel.value >>> 0)
    if (!r && track) assert.equal(e.access.value,0,'linear memory access on denial')
    return {receipt:{status, sent, queries, attempts},ticks}
  }
}

export function replay(bytes,table) {
  const c = !table
  const count = instance(metered(bytes,{memory:true}),c,true)
  const plain = instance(bytes,c,false)
  const usage = {}
  const names = new Map(Object.entries(workloads).map(([key,r]) => [r,key]))
  let denials = 0, samples = 0, largest = 0, maxFraction = 0
  function check(n,grant,fuel,r) {
    const expected = r ? model(r) : {status:0,sent:null,queries:[],attempts:[]}
    try {
      const {receipt,ticks} = count(n,grant,fuel,r)
      assert.deepEqual(receipt,expected)
      assert.deepEqual(plain(n,grant,fuel,r).receipt,expected)
      assert(ticks > 0 && ticks <= fuel)
      if (names.has(r)) usage[names.get(r)] = [ticks,fuel]
      largest = Math.max(ticks,largest)
      maxFraction = Math.max(maxFraction,ticks/fuel)
      if (r) ++samples
      else ++denials
    } catch (err) {
      err.message = (r ? 'sample ' + samples : 'denial ' + denials) + ' n=' + n + ' ' + err.message
      throw err
    }
  }
  const row = n => c ? [...price(n),costLimit(Math.floor(n/2))] : table.rows[n]
  for (const r of requests()) {
    const n = r.batch.length, q = row(n)
    check(n,q.slice(0,3),q[4],r)
  }
  for (let n = 0; n <= 512; ++n) {
    const q = row(n)
    for (let k = 0; k < 3; ++k) {
      const grant = q.slice(0,3)
      if (grant[k]) {
        --grant[k]
        check(n,grant,q[4])
      }
    }
  }
  for (const n of [513,65536,MAX])
    check(n,[MAX,MAX,MAX],c ? costLimit(256) : table.imageOps)
  return {samples,denials,usage,largest,maxFraction}
}
