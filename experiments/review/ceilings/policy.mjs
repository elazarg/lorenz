// Keep the frozen trial unchanged. Give its C requests to the unaltered
// guest and a metered copy, this time with the proposed length ceilings.
import assert from 'node:assert/strict'
import {metered} from '../policy-control/meter.mjs'
import {MAX, abort, costLimit, model, price, requests, workloads} from '../suppliers/cases.mjs'

function load(bytes,track) {
  const stop=Symbol()
  let request, receipt
  const host={
    limits(key) {
      const id=key>>>0, v=request.lookup(id)
      receipt.queries.push([id,v])
      if (v===abort) throw stop
      return BigInt(v ?? 2**32)
    },
    publish(ptr,n) {
      assert(n>=0 && n<=768)
      const view=new DataView(e.memory.buffer,ptr>>>0,n*4)
      receipt.sent=Array.from({length:n},(_,j)=>view.getUint32(4*j,true))
      receipt.attempts.push(request.reply)
      if (request.reply===abort) throw stop
      return Number(request.reply)
    }
  }
  const e=new WebAssembly.Instance(new WebAssembly.Module(bytes),{host}).exports
  assert.equal(e.run.length,6)
  assert.equal(e.memory.buffer.byteLength,65536)
  assert.throws(()=>e.memory.grow(1),RangeError)
  const input=new DataView(e.memory.buffer,e.input(),2048)
  return (n,grant,limit,r)=>{
    request=r
    receipt={status:null,sent:null,attempts:[],queries:[]}
    if (r) r.batch.forEach((x,i)=>input.setUint32(4*i,x,true))
    if (track) {
      e.fuel.value=limit
      e.access.value=0
    }
    try {
      receipt.status=e.run(n,...grant,r?.calls ?? MAX,r?.control ?? MAX)
    } catch (err) {
      if (err!==stop) {
        if (track && err instanceof WebAssembly.RuntimeError && e.fuel.value===0)
          throw Error('cutoff at n='+n+' after '+receipt.attempts.length+' publications')
        throw err
      }
    }
    if (track && !r) assert.equal(e.access.value,0,'memory on denial')
    return {receipt,ticks:track && limit-(e.fuel.value>>>0)}
  }
}

export function testPolicy(bytes,table) {
  const plain=load(bytes,false), count=load(metered(bytes,{memory:true}),true)
  const names=new Map(Object.entries(workloads).map(([k,v])=>[v,k]))
  const usage={}
  let samples=0, denials=0, largest=0, maxFraction=0
  function test(n,grant,r) {
    const expected=r ? model(r) : {status:0,sent:null,queries:[],attempts:[]}
    const limit=n<=512 ? table[n] : costLimit(256)
    const {receipt,ticks}=count(n,grant,limit,r)
    assert.deepEqual(receipt,expected)
    assert.deepEqual(plain(n,grant,limit,r).receipt,expected)
    assert(ticks>0 && ticks<=limit)
    if (names.has(r)) usage[names.get(r)]=[ticks,limit]
    if (n<=512) {
      largest=Math.max(largest,ticks)
      maxFraction=Math.max(maxFraction,ticks/limit)
    }
    if (r) ++samples
    else ++denials
  }
  for (const r of requests()) test(r.batch.length,price(r.batch.length).slice(0,3),r)
  for (let n=0; n<=512; ++n) for (let k=0; k<3; ++k) {
    const grant=price(n).slice(0,3)
    if (grant[k]) {
      --grant[k]
      test(n,grant)
    }
  }
  for (const n of [513,65536,MAX]) test(n,[MAX,MAX,MAX])
  return {samples,denials,usage,largest,maxFraction}
}
