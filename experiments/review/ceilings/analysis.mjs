// Evaluate a complete prefix of lengths, or return no prices at all.
import assert from 'node:assert/strict'
import {spawnSync} from 'node:child_process'
import {fileURLToPath} from 'node:url'
import {analyze} from './analyzer.mjs'

function bitvector(bytes,n) {
  const script = fileURLToPath(new URL('bitvector/counts.py',import.meta.url))
  const result = spawnSync('python3',['-B',script,'-',n],{
    input:bytes,encoding:'utf8',timeout:120000,killSignal:'SIGKILL',
  })
  if (result.error?.code === 'ETIMEDOUT') throw Error('solver wall timeout')
  if (result.status !== 0) {
    console.error(result.stderr)
    throw Error('solver process failed')
  }
  const answer = JSON.parse(result.stdout)
  if (answer.failure) throw Error(answer.failure)
  return answer
}

function intervals(bytes,n) {
  const quote = analyze(bytes,n)
  if (n <= 512) return Array.from({length:n+1}, (_,i) => quote(i).ops)
  const table = []
  for (const {lo,hi,ops} of quote.batch().buckets) {
    assert.equal(lo,table.length)
    for (let i=lo; i<=hi; ++i) table.push(ops)
  }
  return table
}

export function check(which,bytes,n) {
  assert(['primary','bitvector'].includes(which))
  const t = performance.now()
  const ms = () => Math.round(performance.now()-t)
  try {
    const table = (which === 'primary' ? intervals : bitvector)(bytes,n)
    assert.equal(table.length,n+1)
    for (const value of table) assert(Number.isInteger(value) && value>0 && value<2**32)
    return {ms:ms(), table, ceiling:Math.max(...table)}
  } catch (e) {
    return {ms:ms(), failure:e.message}
  }
}
