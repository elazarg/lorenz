// Develop only on synthetic loops and the two named C controls.
import assert from 'node:assert/strict'
import {execFileSync} from 'node:child_process'
import {mkdtempSync, readFileSync, rmSync} from 'node:fs'
import {tmpdir} from 'node:os'
import {join} from 'node:path'
import {fileURLToPath} from 'node:url'
import {metered} from '../policy-control/meter.mjs'
import {buildC} from '../suppliers/c.mjs'
import {analyze} from './analyzer.mjs'
import {check} from './analysis.mjs'

const MAX = 0xffffffff
const which = process.argv[2] ?? 'primary'

function wat(body) {
  const src = `(module
    (import "host" "word" (func $word (result i32)))
    (memory (export "memory") 1)
    (global $g (mut i32) (i32.const 0))
    (func (export "run") (param $n i32) (param $x i32) (result i32)
      (local $i i32) (local $j i32)
      ${body} i32.const 0))`
  return execFileSync('wat2wasm',['-','--output=-'],{input:src})
}

const enter = 'local.get $n i32.eqz if i32.const 1 return end'
const up = 'local.get $i i32.const 1 i32.add local.tee $i local.get $n i32.ne br_if 0'
const down = 'local.get $i i32.const -1 i32.add local.tee $i br_if 0'
const fail = {
  reset: `${enter} loop i32.const 0 local.set $i ${up} end`,
  zero: `${enter} loop local.get $i local.get $x i32.add local.tee $i local.get $n i32.ne br_if 0 end`,
  wrap: `${enter} loop local.get $i i32.const 2 i32.add local.tee $i local.get $n i32.ne br_if 0 end`,
  payload: `i32.const 0 i32.load local.set $i loop ${down} end`,
  imported: `call $word local.set $i loop ${down} end`,
  global: `global.get $g local.set $i loop ${down} end`,
  secondEdge: `${enter} loop local.get $x br_if 0 ${up} end`,
  zeroDistance: `loop ${down} end`,
  // Only n=7 can diverge. The entire table has to be refused.
  hole: 'local.get $n i32.const 7 i32.eq if loop br 0 end end',
  changedTarget: `loop local.get $i i32.const 2 i32.add local.set $n ${up} end`,
}
for (const [name,body] of Object.entries(fail)) {
  const bytes = wat(body)
  const result = check(which,bytes,8)
  assert(result.failure && !result.table, name+' was accepted')
  assert.match(result.failure,/loop|analysis limit|timeout/)
  if (which === 'primary') assert.throws(()=>analyze(bytes,8).batch(),/loop|analysis limit/)
}
const pass = {
  up: `${enter} loop ${up} end`,
  down: `${enter} local.get $n local.set $i loop ${down} end`,
  guarded: `local.get $n local.set $i loop local.get $i i32.eqz if i32.const 1 return end ${down} end`,
  empty: 'loop end i32.const 0 drop',
  break: `${enter} block loop local.get $x br_if 1 ${up} end end`,
  // Exiting the inner loop early still advances the outer one.
  nested: `${enter} local.get $n local.set $j loop
    local.get $j local.set $i block loop local.get $x br_if 1 ${down} end end
    local.get $j i32.const -1 i32.add local.tee $j br_if 0 end`,
}
if (which === 'primary') Object.assign(pass,{
  throughZero: `i32.const -3 local.set $i loop ${up} end`,
  byTwo: `${enter} loop local.get $i i32.const 2 i32.add local.tee $i local.get $n i32.lt_u br_if 0 end`,
  arbitrary: `local.get $x i32.const 128 i32.gt_u if i32.const 1 return end
    local.get $x i32.eqz if i32.const 1 return end local.get $x local.set $i loop ${down} end`,
  divided: `local.get $n i32.const 3 i32.div_u local.tee $i i32.eqz
    if i32.const 1 return end loop ${down} end`,
})
let samples=0
for (const [name,body] of Object.entries(pass)) {
  const bytes=wat(body)
  const q=check(which,bytes,32)
  assert(q.table,name+' '+q.failure)
  const e=new WebAssembly.Instance(new WebAssembly.Module(metered(bytes)),{host:{word:()=>0}}).exports
  for (let n=0; n<=32; ++n) for (const x of [0,1,2,3,127,128,129,MAX]) {
    e.fuel.value=q.table[n]
    e.run(n,x)
    assert((e.fuel.value>>>0)<q.table[n])
    ++samples
  }
}
console.log(which,'refused',Object.keys(fail).length,'controls and bounded',samples,'synthetic requests')

function policy() {
  const dir=mkdtempSync(join(tmpdir(),'policy-'))
  try {
    const out = join(dir,'policy.wasm')
    // Same flags as ../policy-control/check.mjs.
    execFileSync('clang', ['--target=wasm32', '-std=c11', '-O2', '-ffreestanding',
      '-Wall', '-Wextra', '-Werror', '-nostdlib', '-Wl,--no-entry,--strip-all,--export-memory',
      '-Wl,-z,stack-size=4096,--initial-memory=65536,--max-memory=65536',
      fileURLToPath(new URL('../policy-control/policy.c',import.meta.url)), '-o', out])
    return readFileSync(out)
  } finally { rmSync(dir,{recursive:true,force:true}) }
}

for (const [name,bytes] of [['table',buildC(new URL('../suppliers/control.c',import.meta.url))],
                            ['policy',policy()]]) {
  const q=check(which,bytes,512)
  assert(q.table,name+' '+q.failure)
  let allowance, count=0, largest=0
  const e=new WebAssembly.Instance(new WebAssembly.Module(metered(bytes)),{
    host:{limits:id=>BigInt(allowance===-1 ? id&1 ? 0 : MAX : allowance),publish:()=>1}
  }).exports
  const data=new Uint32Array(e.memory.buffer,e.input(),512)
  for (let n=0; n<=512; ++n) {
    for (let i=0; i<n; i+=2) { data[i]=i>>1; data[i+1]=1 }
    for (allowance of [0,MAX,-1,2**32]) for (const mode of [0,1,2]) {
      e.fuel.value=q.table[n]
      if (name==='policy') e.run(n,n>>1,MAX,MAX,mode)
      else e.run(n,MAX,MAX,MAX,MAX,n>>1)
      const ticks=q.table[n]-(e.fuel.value>>>0)
      assert(ticks>0 && ticks<=q.table[n])
      largest=Math.max(largest,ticks)
      ++count
    }
  }
  console.log(which,name,{ms:q.ms,ceiling:q.ceiling,count,largest})
}
