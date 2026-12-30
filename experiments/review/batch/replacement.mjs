// A cheaper replacement passes the ordinary checks yet erases a balance.
// Exercise the same image check used before opening the installed worker.
import assert from 'node:assert/strict'
import {execFileSync} from 'node:child_process'
import {mkdtempSync, readFileSync, rmSync, writeFileSync} from 'node:fs'
import {join} from 'node:path'
import {tmpdir} from 'node:os'
import {fileURLToPath} from 'node:url'
import {compileChecked} from './deploy.mjs'
import {loadCertified} from '../../../tools/plugin.mjs'

const example = file => fileURLToPath(new URL('../../../examples/plugins/' + file, import.meta.url))
const src = example('allowance.lor')
const ref = example('allowance.lorlib')
const rows = example('allowance-rows.lorlib')
const dir = mkdtempSync(join(tmpdir(),'lorenz-replace-'))
try {
  const replacement = join(dir,'bad.lorlib')
  const binary = join(dir,'bad.wasm')
  const cli = process.env.LORENZ || 'lorenz'
  writeFileSync(replacement,readFileSync(rows,'utf8').replace('remaining = r.limit - r.total','remaining = 0'))
  const flags = ['--replace',ref,replacement,'--ops','3396780','--pages','1']
  execFileSync(cli,['check',replacement,'--against',ref])
  execFileSync(cli,['compile',src,binary,...flags])
  const run = loadCertified(readFileSync(binary),src,[6],flags)
  const {steps,cells,frames} = run.quote.source
  const input = [501,2500,733,1200,501,700]
  const limits = new Map([[501,3500],[733,1200]])
  const result = run(input,[steps,cells,frames,3,4400],{
    limits:key => limits.get(key) ?? null, publish:() => true
  })
  assert.equal(steps,571)
  assert.equal(result.status,4)
  assert.deepEqual(result.sent,[501,3200,0,733,1200,0])
  assert.throws(() => compileChecked('rows',src,flags),/rows image differs from the checked batch deployment/)
  console.log(JSON.stringify({steps,ops:run.quote.guest.ops,offered:result.sent,
    expected:[501,3200,300,733,1200,0],installed:false}))
} finally { rmSync(dir,{recursive:true,force:true}) }
