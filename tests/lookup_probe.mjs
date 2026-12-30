// Compare the Lean predictions with independent runs of both emitted modules.
import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import { join } from 'node:path'
import { load, PublicationError, LookupError } from '../tools/plugin.mjs'

const dir = process.argv[2]
let runs = 0
for (const name of ['allowance', 'echo']) {
  const run = load(readFileSync(join(dir, name + '.wasm')))
  const cases = readFileSync(join(dir, name + '.jsonl'), 'utf8').trim().split('\n')
  for (const line of cases) {
    const [xs, args, lookup, delivery, expected] = JSON.parse(line)
    function query(k) {
      if (k === 733 && lookup === 2) throw Error('test abort')
      if (k === 733 && lookup === 1) return null
      return k === 501 ? 3500 : 1200
    }
    const publish = port => () => {
      if (delivery === 3) throw Error('test abort')
      return delivery === 0 || (delivery === 2 && port !== 'first')
    }
    const host = name === 'echo'
      ? {stock: query, first: publish('first'), backup: publish('backup')}
      : {limits: query, publish: publish('publish')}
    let actual
    try {
      actual = run(xs, args, host)
    } catch (e) {
      if (!(e instanceof PublicationError || e instanceof LookupError)) throw e
      assert.equal(e.cause.message, 'test abort')
      actual = e.receipt
    }
    assert.deepEqual(actual, expected)
    ++runs
  }
}
assert.equal(runs, 768)
console.log('Node matched all 768 predicted lookup receipts')
