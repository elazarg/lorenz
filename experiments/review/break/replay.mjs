// Run the submitted binary itself and a WABT-instrumented copy in fresh guests.
// Each guest is reused across calls so leaked cursor or publication state is visible.
import { readFileSync } from 'node:fs'
import assert from 'node:assert/strict'

const { binary, metered, limit, cases } = JSON.parse(readFileSync(0, 'utf8'))

function guest(path, count) {
  let sent, answer
  const { exports: m } = new WebAssembly.Instance(
    new WebAssembly.Module(readFileSync(path)),
    { lorenz: { publish(offset, n) {
      assert.equal(sent, null, 'multiple calls')
      assert.equal(offset, 4 * limit)
      assert.ok(0 <= n && n <= limit)
      sent = Array.from(new Uint32Array(m.memory.buffer, offset, n))
      return answer
    } } })
  return (item, params, expected, accept) => {
    const { xs, args, out, scratch, reads } = item
    const cells = new Uint32Array(m.memory.buffer)
    cells.fill(0xd3c2b1a0)
    if (xs.length <= limit) cells.set(xs)
    sent = null
    answer = +accept
    if (count) m.ops.value = m.reads.value = m.writes.value = 0
    const status = m.run(xs.length, ...params, ...args)
    assert.equal(status, expected)
    assert.deepEqual(sent, expected >= 3 ? out : null)
    if (xs.length <= limit) assert.deepEqual(Array.from(cells.subarray(0, xs.length)), xs)
    const written = expected === 0 ? [] : scratch
    assert.deepEqual(Array.from(cells.subarray(limit, limit + written.length)), written)
    assert.equal(cells[limit + written.length], 0xd3c2b1a0)
    if (!count) return
    assert.equal(m.reads.value, expected === 0 ? 0 : reads, 'words read')
    assert.equal(m.writes.value, written.length, 'scratch writes')
    return m.ops.value
  }
}
const raw = guest(binary, false)
const probe = guest(metered, true)
const results = {}
let calls = 0
for (const item of cases) {
  const { id, xs, steps, cells, out } = item
  const check = (args, status, accept = true) => {
    try {
      raw(item, args, status, accept)
      calls++
      return probe(item, args, status, accept)
    } catch (e) {
      throw new Error(JSON.stringify([id, args, xs.slice(0, 10)]) + '\n' + e.stack)
    }
  }
  if (xs.length > limit) {
    check([0xffffffff, 0xffffffff, 1, 1], 0)
    continue
  }
  const valid = out !== null
  results[id] = check([steps, cells, 1, 1], valid ? 4 : 1)
  check([steps - 1, cells, 1, 1], 0)
  if (cells) check([steps, cells - 1, 1, 1], 0)
  check([steps, cells, 0, 1], 0)
  check([steps, cells, 1, 0], valid ? 2 : 1)
  check([steps, cells, 1, 1], valid ? 3 : 1, false)
}
process.stdout.write(JSON.stringify({ calls, results }))
