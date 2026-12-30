// Test-only WABT round-trip for these straight-line WAT listings.
// Spend one tick before each original instruction, including a block's
// entry and a call. The else/end delimiters and the meter itself cost zero.
import {execFileSync} from 'node:child_process'
import assert from 'node:assert/strict'

export function metered(bytes, {memory = false} = {}) {
  const wat = execFileSync('wasm2wat', ['-'], {input:bytes, encoding:'utf8'})
  const tick = 'global.get $fuel i32.eqz if unreachable end ' +
    'global.get $fuel i32.const 1 i32.sub global.set $fuel'
  const code = wat.trimEnd().slice(0,-1).split('\n').map(line => {
    if (!/^    /.test(line) || /^    \(local /.test(line)) return line
    const op = line.trimStart().split(/[ )]/)[0]
    if (op === 'else' || op === 'end') return line
    assert.match(op, /^(i32\.|i64\.|local\.|global\.|block$|loop$|br$|br_if$|if$|return$|call$|select$|drop$)/)
    // Count a load or store at the instruction itself. The stack
    // arguments remain untouched under this instrumentation.
    const access = memory && /^(i32|i64)\.(load|store)/.test(op)
      ? ' global.get $access i32.const 1 i32.add global.set $access' : ''
    return tick + access + '\n' + line
  })
  if (memory) code.push('(global $access (export "access") (mut i32) (i32.const 0))')
  code.push('(global $fuel (export "fuel") (mut i32) (i32.const -1)))')
  return execFileSync('wat2wasm', ['-', '--output=-'], {input:code.join('\n')})
}
