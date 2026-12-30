"""Check typed word replies and a shared call grant across private and published work."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
EX = ROOT / "examples/plugins"

HOST = r"""
import assert from 'node:assert/strict'
import {spawnSync} from 'node:child_process'
import {existsSync, readFileSync, writeFileSync} from 'node:fs'
import {load, loadCertified, LookupError, PublicationError, selectCertified} from './tools/plugin.mjs'

const dir = process.argv[1], base = 'allowance'
function candidate(key) {
  const source = (key === base ? 'examples/plugins' : dir) + '/' + key + '.lor'
  return {source, bytes: readFileSync(dir + '/' + key + '.wasm')}
}
function checked(key, n = 6, options = []) {
  const {bytes, source} = candidate(key)
  return loadCertified(bytes, source, [n], options)
}
function grant(f, calls, total = 2800) {
  const {steps, cells, frames} = f.quote.source
  return [steps, cells, frames, calls, total]
}
const batch = [501,1700,733,300,501,800], packet = [501,2500,1000,733,300,900]
const q1 = {key:501, value:3500}, q2 = {key:733, value:1200}
const both = [q1,q2], sent = {port:'publish', accepted:true}
const limits = key => key === 501 ? 3500 : key === 733 ? 1200 : null
const accept = {limits, publish: () => true}
const silent = {limits:assert.fail, publish:assert.fail}
const item = candidate(base), raw = load(item.bytes), run = checked(base)
const max = 0xffffffff
assert.deepEqual(run.quote.lookup, {name:'limits',stride:3,key:0,slot:2,limit:256})
assert(Object.isFrozen(run.quote.lookup) && !Object.hasOwn(run.quote,'ports'))
assert.equal(run.quote.source.calls, 5)
assert.equal(checked(base, 512).quote.source.calls, 257)
assert.equal(run.quote.schema, 'lorenz.plugin.v1')

function check(r, status, calls, queries = [], attempts = [], payload = null) {
  const spent = queries.length + attempts.length
  assert.deepEqual(r, {status, sent:payload, queries, attempts, spent, remaining:calls-spent})
  for (const x of [r, r.queries, r.attempts, ...r.queries, ...r.attempts]) assert(Object.isFrozen(x))
  if (payload) assert(Object.isFrozen(r.sent))
}

const bound = checked(base, 6, ['--words','2800'])
assert.equal(bound.quote.schema, 'lorenz.plugin.v2')
const trap = {length:6, get 0() { assert.fail('premature input read') }}
assert.throws(() => bound(trap, grant(bound,3,9), silent), /word arguments differ/)
for (const table of [undefined, {publish:accept.publish}, {limits}, {...accept, extra:limits},
                     Object.create(accept), {get limits() { assert.fail() }, publish:accept.publish}]) {
  assert.throws(() => run(trap, grant(run,3), table), /port/)
}

for (const execute of [raw, run, bound]) {
  const short = grant(run,3)
  short[0]--
  check(execute(trap, short, silent), 0,3)
  check(execute([501,1700,733,300,501,0], grant(run,3), silent), 1,3)
  check(execute(batch, grant(run,0), silent), 2,0)
  check(execute(batch, grant(run,1), accept), 2,1,[q1])
  check(execute(batch, grant(run,2), accept), 2,2,both)
  check(execute(batch, grant(run,3), accept), 4,3,both,[sent],packet)
  check(execute(batch, grant(run,4), {limits, publish:() => false}),
        3,4,both,[{...sent,accepted:false}],packet)
  // Missing stops immediately. A genuine zero reaches the consumer,
  // which sees all the results before it rejects the payment.
  check(execute(batch, grant(run,3), {limits:() => null, publish:assert.fail}),
        5,3,[{key:501,value:null}])
  check(execute(batch, grant(run,2), {limits:k => k === 501 ? 3500 : null, publish:assert.fail}),
        5,2,[q1,{key:733,value:null}])
  check(execute(batch, grant(run,2), {limits:k => k === 501 ? 0 : 1200, publish:assert.fail}),
        1,2,[{key:501,value:0},q2])
}

// A malformed shape is rejected before the first call. An empty
// producer can still publish an empty result and spend just one credit.
for (const key of ['short','ragged']) {
  const f = checked(key)
  check(f(batch, grant(f,3), silent), 1,3)
}
const empty = checked(base, 0)
assert.equal(empty.quote.source.calls, 1)
check(empty([], grant(empty,1,0), {limits:assert.fail,publish:() => true}), 4,1,[],[sent],[])

// Each record spends a credit, even when both authorize the same key.
const byAmount = checked('amount')
let repeats = 0
const readAmount = key => { assert.equal(key, 2500); repeats++; return 3000 }
const repeated = {key:2500, value:3000}
const same = byAmount([501,1700,733,2500,501,800], grant(byAmount,3,5000),
                      {limits:readAmount,publish:accept.publish})
check(same, 4,3,[repeated,repeated],[sent],[501,2500,500,733,2500,500])
assert.equal(repeats, 2)

// A single request assumes a snapshot. Changing an earlier answer must
// interrupt before publication, including a change to a missing result.
for (const f of [byAmount, load(candidate('amount').bytes)]) {
  for (const changed of [3001, null]) {
    let count = 0
    assert.throws(() => f([501,1700,733,2500,501,800], grant(byAmount,3,5000), {
      limits: () => ++count === 1 ? 3000 : changed, publish:assert.fail
    }), e => {
      assert(e instanceof LookupError)
      assert.match(e.cause.message, /snapshot/)
      check(e.receipt, null,3,[repeated,{key:2500,aborted:true}])
      return true
    })
    assert.equal(count, 2)
  }
  const next = f([501,1700,733,2500,501,800], grant(byAmount,3,5000),
                 {limits:() => 3001, publish:accept.publish})
  assert.deepEqual(next.sent,[501,2500,501,733,2500,501])
}

// Neither the callback table nor a sink's scratch copy can change the
// ongoing request. Only unsigned keys cross the lookup boundary.
const keys = []
let copy
const table = {
  limits(...args) {
    assert.equal(this, undefined)
    assert.equal(args.length, 1)
    keys.push(args[0])
    table.limits = table.publish = assert.fail
    return max
  },
  publish(xs) { copy = xs; xs.fill(0); return true }
}
const result = run([0,1,max,2,0,3], grant(run,4,6), table)
assert.deepEqual(keys, [0,max])
assert.notStrictEqual(result.sent, copy)
check(result, 4,4,[{key:0,value:max},{key:max,value:max}],[sent],[0,4,max-4,max,2,max-2])

// A normal missing result never aliases an exception or a bad return.
const invalid = [undefined, true, '0', -1, 1.5, max+1, NaN, 1n, {}, Promise.resolve(0)]
for (const [callback, reason] of [
  ...invalid.map(value => [() => value, /32-bit/]),
  [() => { throw Error('snapshot offline') }, /offline/],
  [() => run(batch, grant(run,3), accept), /reenter/]
]) {
  let reads = 0
  const read = key => ++reads === 1 ? limits(key) : callback()
  assert.throws(() => run(batch, grant(run,4), {limits:read,publish:assert.fail}), e => {
    assert(e instanceof LookupError)
    assert.match(e.cause.message, reason)
    check(e.receipt, null,4,[q1,{key:733,aborted:true}])
    return true
  })
  assert.equal(reads, 2)
}

const multi = checked('routed')
assert.equal(multi.quote.source.calls, 6)
const refused = {port:'primary', accepted:false}, backup = {port:'backup', accepted:true}
const routes = {limits, primary:xs => { xs.pop(); return false }, backup:xs => {
  assert.deepEqual(xs, packet)
  return true
}}
check(multi(batch, grant(multi,3), routes), 2,3,both,[refused],packet)
check(multi(batch, grant(multi,4), routes), 4,4,both,[refused,backup],packet)
check(multi(batch, grant(multi,5), {...routes,backup:() => false}),
      3,5,both,[refused,{...backup,accepted:false}],packet)
for (const abort of [() => 1, () => { throw Error('sink') }]) {
  assert.throws(() => multi(batch, grant(multi,5), {...routes,backup:abort}), e => {
    assert(e instanceof PublicationError)
    check(e.receipt, null,5,both,[refused,{...backup,accepted:null}],packet)
    return true
  })
}

const args = grant(run,4)
const pick = selectCertified([item,item], [6], args)
args.fill(0)
for (let i = 0; i < 2; i++) {
  const r = pick.run(batch, accept)
  check(r, 4,4,both,[sent],packet)
  check(run(batch, grant(run,r.remaining), accept), 2,1,[q1])
}
for (const key of ['ordinary','other','short','ragged','amount','slot']) {
  assert.throws(() => selectCertified([item,candidate(key)], [6], [0,0,0,0,2800]), /lookups differ/)
}

// The file driver cannot infer a snapshot from the bytes of the input.
const input = dir + '/batch', output = dir + '/output'
writeFileSync(input, Buffer.from([1,2,3,4,5,6]))
const cli = spawnSync(process.execPath, ['tools/plugin.mjs', dir + '/allowance.wasm',
  '--bytes', input, ...grant(run,4,12).map(String), '--write', output], {encoding:'utf8'})
assert.equal(cli.status, 2)
assert.match(cli.stderr, /explicit callbacks/)
assert(!existsSync(output))
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lorenz", type=Path, default=ROOT / ".lake/build/bin/lorenz")
    cli = parser.parse_args().lorenz.resolve()
    node = shutil.which("node")
    if not node:
        print("Skipping typed lookup host checks because Node is unavailable")
        return
    with TemporaryDirectory() as folder:
        tmp = Path(folder)
        source = EX / "allowance.lor"
        original = source.read_text()
        shutil.copy(EX / "allowance.lorlib", tmp)
        for key, text in {
            "allowance": original,
            "routed": original.replace("publish with", "publish to primary else backup with"),
            "ordinary": original.replace("lookup limits stride 3 key 0 into 2 upto 256", ""),
            "other": original.replace("lookup limits", "lookup alternate"),
            "short": original.replace("upto 256", "upto 1"),
            "ragged": original.replace("stride 3", "stride 4"),
            "amount": original.replace("key 0", "key 1"),
            "slot": original.replace("into 2", "into 1"),
        }.items():
            src = source if key == "allowance" else tmp / (key + ".lor")
            if src != source:
                src.write_text(text)
            subprocess.run([cli, "compile", src, tmp / (key + ".wasm")], cwd=ROOT,
                           stdout=subprocess.DEVNULL, check=True, timeout=15)
        subprocess.run([node, "--input-type=module", "-e", HOST, tmp], cwd=ROOT,
                       env=dict(os.environ, LORENZ=str(cli)), timeout=30, check=True)
    print("Checked typed lookups, call debits, publication, host errors and candidate compatibility")


if __name__ == "__main__":
    main()
