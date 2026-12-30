// Charge the original operators. Validation and a second enumeration of
// instructions by wasm-objdump keep the WAT edit specific to this trial.
import assert from 'node:assert/strict'
import {execFileSync} from 'node:child_process'

const tick = 'global.get $ticks i32.eqz if i32.const 1 global.set $cutoff unreachable end ' +
  'global.get $ticks i32.const 1 i32.sub global.set $ticks'
const charge = op => !['else','end'].includes(op)

function metered(raw) {
  const text = (tool,args) => execFileSync(tool,args,{input:raw,encoding:'utf8',maxBuffer:1<<25})
  const ops = []
  for (const row of text('wasm-objdump',['-d','-']).split('\n')) {
    const op = row.match(/\|\s+([^\s]+)/)?.[1]
    if (op && !op.startsWith('local[') && charge(op)) ops.push(op)
  }
  const wat = text('wasm2wat',['-']).trimEnd()
  assert(wat.endsWith(')'))
  const seen = []
  const lines = wat.slice(0,-1).split('\n').map(line => {
    const op = line.match(/^    \s*([a-z][a-z0-9._]*)/)?.[1]
    if (!op || !charge(op)) return line
    seen.push(op)
    return '    ' + tick + '\n' + line
  })
  assert.deepEqual(seen,ops)
  lines.push('(global $ticks (export "ticks") (mut i32) (i32.const -1))',
             '(global $cutoff (export "cutoff") (mut i32) (i32.const 0)))')
  return execFileSync('wat2wasm',['-','--output=-'],{input:lines.join('\n'),maxBuffer:1<<25})
}

export const MAX = 0x7fffffff

export function guest(raw) {
  const bare = new WebAssembly.Module(raw)
  assert.deepEqual(WebAssembly.Module.imports(bare),[])
  const limited = new WebAssembly.Module(metered(raw))
  return (input,cap = null) => {
    const e = new WebAssembly.Instance(cap === null ? bare : limited).exports
    e._initialize?.()
    const address = e.payload.value
    new Uint8Array(e.memory.buffer,address,input.length).set(input)
    if (cap !== null) {
      assert(Number.isInteger(cap) && cap >= 0 && cap <= MAX)
      e.ticks.value = cap
    }
    let status
    try {
      status = e.run(input.length) >>> 0
    } catch (error) {
      if (!(error instanceof WebAssembly.RuntimeError) || cap === null || e.cutoff.value !== 1)
        throw error
      assert.equal(e.ticks.value,0)
      return {spent:cap,result:null}
    }
    const spent = cap === null ? null : cap - e.ticks.value
    if (cap !== null) assert(spent > 0 && spent <= cap && !e.cutoff.value)
    const data = e.output ? Buffer.from(new Uint8Array(e.memory.buffer,e.output.value,status)) : null
    return {spent,result:{status,data}}
  }
}
