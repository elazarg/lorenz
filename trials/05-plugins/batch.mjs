// Run many inputs on one compiled plugin. Reads {wasm, runs:[[input, args]]} as JSON.
import { readFileSync } from 'node:fs'
const { load } = await import(process.argv[2])
const { wasm, runs } = JSON.parse(readFileSync(0, 'utf8'))
const invoke = load(readFileSync(wasm))
console.log(JSON.stringify(runs.map(([input, args]) => {
  try { const r = invoke(input, args); return [r.status, r.sent] } catch (e) { return ['error', String(e)] }
})))
