// Keep one instance per certified module to exercise reused scratch.
import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import { load } from '../../tools/plugin.mjs'

const [, , file, program] = process.argv
const run = load(readFileSync(file))
for (const [input, args, expected] of JSON.parse(readFileSync(0, 'utf8'))) {
  assert.deepEqual(run(input, args, () => expected.status !== 3), expected)
}

if (program === 'topk' || program === 'direct') {
  const grant = [4000000, 5120, 1, 1]
  assert.throws(() => run([], grant), /expected 5 arguments/)
  assert.throws(() => run([], [...grant, 2 ** 32]), /unsigned 32-bit word/)
  assert.throws(() => run([-1], [...grant, 1]), /unsigned 32-bit word/)

  // Admission must precede staging, including the first element.
  for (const length of [1, 4097]) {
    const data = { length, get 0() { throw Error('accessed denied sample') } }
    const steps = length === 1 ? 0 : grant[0]
    assert.deepEqual(run(data, [steps, 5120, 1, 1, 1]), {
      status: 0, sent: null, spent: 0, remaining: 1
    })
  }
}
