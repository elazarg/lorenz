// Score a frozen supplier pair in a checkout matching the pinned checker.
import assert from 'node:assert/strict'
import {execFileSync} from 'node:child_process'
import {copyFileSync, existsSync, mkdtempSync, readFileSync, rmSync} from 'node:fs'
import {tmpdir} from 'node:os'
import {join, resolve} from 'node:path'
import {fileURLToPath, pathToFileURL} from 'node:url'
import {installSupplier, openFunded} from '../batch/budget.mjs'
import {buildC} from './c.mjs'
import {costLimit, price} from './cases.mjs'
import {replay} from './replay.mjs'

const root = fileURLToPath(new URL('../../../',import.meta.url))
const client = join(root,'examples/plugins/allowance-rows.lor')
const old = client + 'lib'
const checker = process.env.LORENZ ||= join(root,'.lake/build/bin/lorenz')
const capture = {stdio:'pipe',encoding:'utf8',timeout:60000}
const run = (...args) => execFileSync(checker,args,capture)

function reason(error) {
  const msg = error.stderr?.trim() || error.message
  for (const key of ['pass price unproved','output width','cannot prove matching',
    'exceeds target limits','invalid Lorenz WebAssembly','requires --words']) {
    if (msg.includes(key)) return key
  }
  const match = /^(sample|denial) \d+ n=\d+( cutoff after \d+ queries and \d+ publications)?/.exec(msg)
  if (match) return match[0]
  return error.code ?? error.name
}

// The briefs allow one file per language. Count nonblank lines after
// stripping comments for a size comparison, independent of the tests.
export function lines(path) {
  return readFileSync(path,'utf8').replace(/\/\*[\s\S]*?\*\//g,'')
    .split('\n').map(line => line.split('//')[0]).filter(line => line.trim()).length
}

function costs(table) {
  const over = {steps:0,cells:0,frames:0,calls:0,guest:0}
  let first = null
  assert.equal(table.rows.length,513)
  for (const [n,row] of table.rows.entries()) {
    const limits = [...price(n),costLimit(Math.floor(n/2))]
    for (const [i,axis] of Object.keys(over).entries()) {
      if (row[i] > limits[i]) {
        ++over[axis]
        first ??= {n,axis,asked:row[i],limit:limits[i]}
      }
    }
  }
  return {image:table.imageOps,over,first}
}

function build(src,dest,flags) {
  run('compile',src,dest,...flags,'--pages','1')
  const table = JSON.parse(run('certify',src,dest,...flags,'--pages','1','--lengths','512','--quote-table'))
  return {bytes:readFileSync(dest),table}
}

function attempt(record,key,task) {
  try {
    record[key] = task()
  } catch (error) {
    record[key] = {failure:reason(error)}
    if (process.env.VERBOSE) console.error(error.message.slice(0,600))
  }
}

export function lorenz(path,{diagnose = true} = {}) {
  const file = resolve(path)
  const out = {}
  const dir = mkdtempSync(join(tmpdir(),'supplier-'))
  try {
    if (!existsSync(file)) return {self:{failure:'missing'},installed:{failure:'missing'}}
    out.lorenzLines = lines(file)
    const local = join(dir,'allowance-rows.lor')
    copyFileSync(client,local)
    copyFileSync(file,local+'lib')
    attempt(out,'self',() => {
      const {bytes,table} = build(local,join(dir,'own.wasm'),[])
      out.standalone = {bytes:bytes.length,...costs(table)}
      return replay(bytes,table)
    })
    if (diagnose) attempt(out,'offers',() => {
      const answer = execFileSync('lake',['env','lean','--run',
        'experiments/review/suppliers/Offers.lean',client,local],{...capture,cwd:root}).trim()
      assert.match(answer,/^(true|false) (true|false)$/)
      return answer.split(' ').map(s => s === 'true')
    })
    attempt(out,'fit',() => {
      const message = run('relink',client,old,file,'--fit')
      assert.match(message,/identical admission gates/)
      return true
    })
    // Issue a strict installation request even after a failed diagnostic.
    attempt(out,'installed',() => {
      const flags = ['--replace',old,file,'--fit','--same']
      const {bytes,table} = build(client,join(dir,'actual.wasm'),flags)
      const policy = installSupplier(file,bytes,{ops:costLimit(256)})
      out.installedCosts = {bytes:bytes.length,...costs(table)}
      for (let n = 0; n <= 512; ++n) {
        const {source,guest} = policy.price(n)
        const q = [source.steps,source.cells,source.frames,source.calls]
        assert.deepEqual(q,price(n))
        assert.deepEqual([...q,guest.ops],table.rows[n])
      }
      assert.equal(out.installedCosts.first,null)
      const worker = openFunded([],policy)
      const bytesIn = Buffer.from('f503c413dd05b009f503bc05','hex')
      const request = {bytes:bytesIn, control:4400, limits:new Map([[501,3500],[733,1200]])}
      const receipt = worker.run(request,worker.quote(bytesIn.length))
      assert.equal(receipt.reason,'accepted')
      assert.deepEqual(worker.read(),[501,3200,300,733,1200,0])
      return replay(bytes,table)
    })
    return out
  } finally { rmSync(dir,{recursive:true,force:true}) }
}

export function score(library,c,options) {
  const out = lorenz(library,options)
  attempt(out,'c',() => {
    if (!existsSync(c)) return {failure:'missing'}
    out.cLines = lines(c)
    const bytes = buildC(c)
    out.cBytes = bytes.length
    return replay(bytes)
  })
  return out
}

if (process.argv[1] && pathToFileURL(process.argv[1]).href === import.meta.url) {
  const folders = process.argv.slice(2)
  if (!folders.length) throw Error('expected folders containing supplier.lorlib and supplier.c')
  for (const folder of folders) {
    const result = score(join(folder,'supplier.lorlib'),join(folder,'supplier.c'))
    console.log(JSON.stringify(result))
  }
}
