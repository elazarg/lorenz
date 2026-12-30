// From a built checkout or an unpacked release, supply the compiler path.
import assert from 'node:assert/strict'
import {execFileSync} from 'node:child_process'
import {mkdtempSync, readFileSync, rmSync} from 'node:fs'
import {tmpdir} from 'node:os'
import {join, resolve} from 'node:path'
import {fileURLToPath} from 'node:url'
import {quote} from './control/booking.mjs'

const release = resolve(process.argv[2])
const {load} = await import(join(release, 'tools/plugin.mjs'))
const dir = mkdtempSync(join(tmpdir(),'booking-'))
const cwd = fileURLToPath(new URL('./control/', import.meta.url))
const call = (...args) => execFileSync(process.env.LORENZ || join(release,'lorenz'), args, {cwd,encoding:'utf8'})

let count = 0, total = 0
for (const [n,b,h,limit] of [[160,24,4,384],[64,192,16,384],[20,0,128,384],
  [11,9600,0,16384],[1,9600,128,16384]]) {
  const [steps,cells,frames] = quote(b,h)
  assert(cells <= limit && frames === 1)
  total += n*steps
  count += n
}
assert.equal(count,256)
assert.equal(total,8163328)
assert(quote(9600,128)[0]*count > 8388608)

function build(client, provider) {
  const wasm = join(dir,client + '-' + provider + '.wasm')
  const file = client + '.lor'
  const flags = ['--pages','1']
  if (provider !== 'bins') {
    const pair = ['bins.lorlib',provider + '.lorlib']
    const text = call('relink',file,...pair)
    assert.match(text,client === 'client' ? /identical admission gates/ : /admission preserved/)
    flags.push('--replace', ...pair)
  }
  const bill = call('compile',file,wasm,...flags)
  assert.equal(call('certify',file,wasm,...flags),bill)
  console.log(client,provider,bill.match(/ops=\d+ bytes=\d+/)[0])
  return load(readFileSync(wasm))
}

try {
  // The first SKU is held. The second bin needs five more.
  const run = (guest,steps) => guest([[3,4,1,5,2,2],[3]], [steps,11,1,1,5], () => true)
  const denied = {status:0,sent:null,spent:0,remaining:1}
  const accepted = {status:4,sent:[5,5],spent:1,remaining:0}
  assert.deepEqual(quote(6,1), [202,11,1])
  for (const key of ['bins','swap','cheaper','refuse']) {
    const guest = build('client',key)
    assert.deepEqual(run(guest,161),denied)
    assert.deepEqual(run(guest,201),denied)
    assert.deepEqual(run(guest,202),key === 'refuse'
      ? {status:1,sent:null,spent:0,remaining:1} : accepted)
  }
  assert.deepEqual(run(build('inherited','bins'),161),denied)
  assert.deepEqual(run(build('inherited','cheaper'),161),accepted)
  console.log(count,'bookings,',total,'steps,',8388608-total,'left')
} finally {
  rmSync(dir,{recursive:true,force:true})
}
