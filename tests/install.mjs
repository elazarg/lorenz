// From a built checkout, run node tests/install.mjs.
import assert from 'node:assert/strict'
import child from 'node:child_process'
import {syncBuiltinESMExports} from 'node:module'
import {mkdtempSync, readFileSync, rmSync} from 'node:fs'
import {tmpdir} from 'node:os'
import {join} from 'node:path'
import {installCertified, loadCertified, LookupError, PublicationError} from '../tools/plugin.mjs'
import {installOwner, loadOwner, dense} from '../tools/owner.mjs'
import {installSupplier, quoteBatch} from '../experiments/review/batch/budget.mjs'

process.env.LORENZ ||= '.lake/build/bin/lorenz'
const dir = mkdtempSync(join(tmpdir(), 'lorenz-install-'))
let sequence = 0
function compile(source, options = []) {
  const file = join(dir, String(sequence++) + '.wasm')
  child.execFileSync(process.env.LORENZ, ['compile', source, file, ...options])
  return readFileSync(file)
}

// Count actual checker launches and exercise malformed responses without
// relying on a shell or an installed second checker.
const spawn = child.spawnSync
let launches = 0, table, replay
child.spawnSync = (cmd, args, options) => {
  if (replay) return {status:0, stdout:JSON.stringify(replay)}
  launches++
  const result = spawn(cmd, args, options)
  if (args.includes('--quote-table') && result.status === 0) table = JSON.parse(result.stdout)
  return result
}
syncBuiltinESMExports()

function once(install) {
  const before = launches
  const at = install()
  assert.equal(launches, before + 1)
  assert(Object.isFrozen(at) && Object.isFrozen(at.guest) && Object.isFrozen(at.guest.denialOps))
  assert.deepEqual(at.guest, {...table.base.guest, ops:table.imageOps})
  return at
}

function compare(at, n, ref) {
  const before = launches
  const run = at(n)
  assert.equal(launches, before)
  assert.deepEqual(run.quote, ref.quote)
  for (const item of [run.quote, run.quote.source, run.quote.lengths, run.quote.guest,
                      run.quote.guest.denialOps, run.quote.words, run.quote.lookup, run.quote.ports,
                      run.quote.layout, run.quote.layout.readerOffsets]) {
    if (item) assert(Object.isFrozen(item))
  }
  return run
}

function grant({quote:{source:{steps,cells,frames,calls}}}, ...words) {
  return [steps,cells,frames,calls,...words]
}

function readings() {
  const src = 'examples/plugins/readings.lor'
  const bytes = compile(src)
  const flags = ['--words','10,80','--pages','1']
  const install = () => installCertified(bytes,src,4,flags)
  const at = once(install)
  for (let i = 0; i <= 4; i++) compare(at, i, loadCertified(bytes,src,[i],flags))
  assert(at.guest.ops > at(4).quote.guest.ops)
  for (let n = 0; n <= 4; n++) {
    assert.deepEqual(at.price(n), at(n).quote)
    assert(Object.isFrozen(at.price(n).source))
  }
  assert.throws(() => at.price(5), RangeError)
  const before = launches
  for (const n of [5,-1,1.1,'3',NaN]) assert.throws(() => at(n), RangeError)
  for (const n of [65537,-1,0.5]) assert.throws(() => installCertified(bytes,src,n), RangeError)
  for (const flag of ['--lengths','--quote-json','--quote-table','--request-ops']) {
    assert.throws(() => installCertified(bytes,src,4,[flag,'0']), /cannot be used/)
  }
  assert.equal(launches,before)
  // Corruption in a row the caller will never use must fail at installation.
  for (const change of [
    q => q.schema = 'other', q => q.rows.pop(), q => q.rows[1].pop(),
    q => q.rows[0][0] = -1, q => q.rows[1][1] = 0, q => q.rows[2][2] = 1.2,
    q => q.rows[3][3] = 2, q => q.rows[2][4] = q.imageOps+1,
    q => q.imageOps = 2**53, q => q.rows[4][0]++, q => q.base.words.reverse(),
    q => q.base.lengths.push(0), q => q.base.wordCount++,
    q => delete q.base.layout, q => q.base.layout.readerOffsets[0] = 4,
    q => q.base.layout.readerOffsets.pop(), q => q.base.layout.readerOffsets[1] = 8,
    q => q.base.layout.readerOffsets[1]--, q => q.base.layout.scratch += 4,
    q => q.base.guest.pages++
  ]) {
    replay = structuredClone(table)
    change(replay)
    assert.throws(install, /invalid|differs/)
    replay = undefined
  }
  replay = structuredClone(table)
  replay.base.ports = ['elsewhere']
  assert.throws(install, /ports differ/)
  replay = undefined
  bytes.fill(0)
  flags[1] = '0,0'
  const run = at(3), second = at(3)
  const args = grant(run,10,80), xs = [10,11,80]
  const poison = {length:3, get 0() { throw Error('element read') }}
  assert.throws(() => run({get length() { assert.fail() }}, grant(run,0,0)), /word arguments/)
  assert.throws(() => run([10], args), /lengths differ/)
  for (const i of [0,1,2]) {
    const short = args.slice()
    short[i]--
    assert.equal(run(poison,short,assert.fail).status,0)
  }
  assert.throws(() => run(poison,args), /element read/)
  assert.equal(run(xs,args,() => {
    assert.throws(() => run(xs,args), /reenter/)
    assert.deepEqual(second(xs,args).sent,xs)
    return false
  }).status,3)
  assert.throws(() => run(xs,args,() => { throw Error('sink') }), PublicationError)
  assert.equal(launches,before)
}

// A certificate tells the host where to stage each reader, including
// later stages' inputs, and which buffer holds the final result.
function layouts() {
  for (const [name, scratch] of [['payout-lengths',4096],['framed-payout',6144]]) {
    const src = 'examples/plugins/' + name + '.lor'
    const bytes = compile(src)
    const read = () => loadCertified(bytes,src,[6,4])
    const {quote} = read()
    assert.deepEqual(quote.layout, {readerOffsets:[0,2048,4096], scratch})
    const change = [
      q => q.layout.readerOffsets[1] = 20, q => q.layout.readerOffsets[1] = 4084,
      q => q.layout.readerOffsets[1] = 23.5, q => q.layout.readerOffsets[2] = 65540,
      q => q.layout.scratch += 4, q => q.layout.scratch = 65540,
      q => q.guest.frames = 3 - q.guest.frames
    ]
    for (const corrupt of change) {
      replay = structuredClone(quote)
      corrupt(replay)
      assert.throws(read, /invalid|differs?/)
      replay = undefined
    }
  }
}

function plugins() {
  function check(name, flags, upto, n, cert = flags) {
    const src = 'examples/plugins/' + name + '.lor', bytes = compile(src,flags)
    const at = once(() => installCertified(bytes,src,upto,cert))
    return compare(at,n,loadCertified(bytes,src,[n],cert))
  }
  const packed = check('paths32',['--packed'],10,6)
  assert.deepEqual(packed(Buffer.from('x.csv\0'),grant(packed,778269558)).sent,[120,46,99,115,118,0])
  assert.throws(() => packed([256,0,0,0,0,0],grant(packed,0)), /byte/)

  // This table exceeds Node's default one MiB child-process buffer.
  const bins = check('byte-histogram',['--byte-input'],64512,3)
  assert.equal(bins([255,0,255],grant(bins)).sent[255],2)
  const empty = check('unvarint',['--byte-input'],0,0)
  assert.deepEqual(empty([],grant(empty)).sent,[])

  const alarms = check('alarm-fallback',[],5,4,['--words','80,4'])
  const reply = alarms([2,87,86,4],grant(alarms,80,4),{primary:()=>false,backup:()=>true})
  assert.deepEqual(reply.sent,[0,1,2])
  assert.equal(reply.spent,2)

  const run = check('allowance',['--replace','examples/plugins/allowance.lorlib',
    'examples/plugins/allowance-rows.lorlib'],512,6)
  const batch = [501,2500,733,1200,501,700], args = grant(run,4400)
  const publish = () => true
  const receipt = run(batch,args,{limits:k=>k===501?3500:1200,publish})
  assert.deepEqual(receipt.sent,[501,3200,300,733,1200,0])
  assert.equal(receipt.spent,3)
  assert.equal(run(batch,args,{limits:()=>null,publish:assert.fail}).status,5)
  assert.throws(() => run(batch,args,{limits:()=>{throw Error('missing')},publish}), LookupError)

  const two = 'examples/plugins/merge.lor'
  const bytes = compile(two)
  assert.throws(() => installCertified(bytes,two,2), /reader|length/)
}

function jointCharge() {
  const src = 'examples/plugins/allowance-rows.lor'
  const old = 'examples/plugins/allowance-rows.lorlib'
  const supplier = 'experiments/review/batch/supplier.lorlib'
  const flags = ['--replace',old,supplier,'--fit','--same','--pages','1']
  const bytes = compile(src,flags)
  installSupplier(supplier,bytes)
  installCertified(bytes,src,512,flags)
  // Synthetic cost rows isolate integer precision. The most expensive
  // length can be in the middle, with a perfectly ordinary last row.
  replay = structuredClone(table)
  const high = Number.MAX_SAFE_INTEGER - 166555
  replay.rows[7][4] = replay.imageOps = high
  const policy = installSupplier(supplier,bytes)
  assert.equal(quoteBatch(2560,0,policy).guestOps, Number.MAX_SAFE_INTEGER)
  assert.equal(quoteBatch(2560,4096,policy).guestOps, Number.MAX_SAFE_INTEGER)
  assert.equal(quoteBatch(2561,0,policy).guestOps, 58*2561 + 49)
  replay.rows[7][4] = replay.imageOps = high + 1
  assert.throws(() => installSupplier(supplier,bytes), /combined guest reservation/)
  replay = undefined
}

function owners() {
  const src = 'lib/append.lorlib', flags = ['--owner','appendAll','--upto','4096']
  function check(extra, params) {
    const bytes = compile(src, [...flags,...extra])
    const opts = {name:'appendAll', upto:4096, maxLength:3, ...params}
    const at = once(() => installOwner(bytes,src,opts))
    assert.throws(() => at(4), RangeError)
    return compare(at,2,loadOwner(bytes,src,{...opts,length:2}))
  }
  const append = check([],{}), resume = check(['--resume','1'],{resume:1})
  const dst = dense([1,2,3]), src2 = dense([7,8])
  const pair = [dst,src2]
  assert.equal(append(pair,[27,12,2],undefined,()=>false).status,3)
  assert.deepEqual(dst.read(),[1,2,3])
  assert.deepEqual(src2.read(),[7,8])
  assert.equal(append(pair,[27,13,2],undefined,assert.fail).status,1)
  const ok = append(pair,[34,13,2])
  assert.throws(() => dst.read(),/moved/)
  const next = resume([ok.owner,ok.source],[200,50,2])
  assert.deepEqual(next.owner.read(),[1,2,3,7,8,7,8])

  const frame = 'examples/owners/frame.lorlib', old = 'lib/framing.lorlib'
  const bytes = compile(frame,['--owner','frame','--upto','16'])
  const opts = {name:'frame', upto:16, replace:[[old,old]], same:true}
  const at = once(() => installOwner(bytes,frame,opts))
  compare(at,16,loadOwner(bytes,frame,{...opts,length:16}))
  assert.throws(() => installOwner(bytes,frame,{...opts,maxLength:17}), /exceeds/)
}

try {
  readings()
  layouts()
  jointCharge()
  plugins()
  owners()
  console.log('Checked one certification per installation, length-specific quotes, calls and owner moves')
} finally {
  child.spawnSync = spawn
  syncBuiltinESMExports()
  rmSync(dir,{recursive:true,force:true})
}
