"""Exercise ordered publication, credit exhaustion and callback failure on compiled guests."""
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
import {existsSync, readFileSync} from 'node:fs'
import {load, loadCertified, PublicationError, selectCertified} from './tools/plugin.mjs'

const dir = process.argv[1]
function candidate(key) {
  const source = dir + '/' + key + '.lor'
  return {source, bytes: readFileSync(dir + '/' + key + '.wasm')}
}
function checked(key, lengths = [4], options = ['--words', '80,4']) {
  const {bytes, source} = candidate(key)
  return loadCertified(bytes, source, lengths, options)
}
function args(run, calls, ...params) {
  const {steps, cells, frames} = run.quote.source
  return [steps, cells, frames, calls, ...params]
}
const pair = candidate('pair'), run = checked('pair'), raw = load(pair.bytes)
const names = ['primary','backup']
assert.deepEqual(run.quote.ports, names)
assert(Object.isFrozen(run.quote.ports))
assert.equal(run.quote.source.calls, 2)
const data = [24,104,17,99], packet = [0,1,3]
const grant = calls => args(run, calls, 80, 4)
const yes = () => true, no = () => false
const backup = {backup: yes, primary: no} // registration order is irrelevant
function expected(status, calls, replies, sent = packet) {
  const attempts = replies.map((accepted, i) => ({port: ['primary','backup','archive'][i], accepted}))
  return {status, sent: replies.length ? sent : null, spent: replies.length,
          remaining: calls - replies.length, attempts}
}
for (const invoke of [run, raw]) {
  assert.deepEqual(invoke(data, grant(0), backup), expected(2,0,[]))
  assert.deepEqual(invoke(data, grant(1), backup), expected(2,1,[false]))
  assert.deepEqual(invoke(data, grant(2), backup), expected(4,2,[false,true]))
  assert.deepEqual(invoke(data, grant(3), {primary: yes, backup: assert.fail}), expected(4,3,[true]))
  assert.deepEqual(invoke(data, grant(2), {primary: no, backup: no}), expected(3,2,[false,false]))
}
const trap = {length: 4, get 0() { assert.fail('denial read an input') }}
const short = grant(2)
short[0]--
assert.deepEqual(run(trap, short, backup), expected(0,2,[]))
assert.deepEqual(raw(data, args(run, 2, 80, 1), backup), expected(1,2,[]))

// All routes must be present even if the first would accept. A caller
// cannot redirect the second attempt by changing the registration table.
for (const table of [undefined, yes, {primary: yes}, {...backup, extra: yes}, {...backup, backup: 1},
                     Object.assign(Object.create({backup: yes}), {primary: yes, other: no}),
                     {primary: yes, get backup() { assert.fail('accessor') }}]) {
  assert.throws(() => run(trap, grant(2), table), /port/)
}
const routes = {
  primary(payload) { payload.fill(0); routes.backup = assert.fail; return false },
  backup(payload) { assert.deepEqual(payload, packet); payload.pop(); return true }
}
const accepted = run(data, grant(2), routes)
assert.deepEqual(accepted, expected(4,2,[false,true]))
for (const x of [accepted, accepted.sent, accepted.attempts, ...accepted.attempts]) assert(Object.isFrozen(x))

// An exception differs from a refusal. No later port gets a turn.
for (const [failure, reason] of [[() => run(data, grant(2), backup), /reenter/],
                                 [() => Promise.resolve(true), /synchronous Boolean/],
                                 [xs => { xs.length = 0; throw Error('sink') }, /sink/]]) {
  for (const first of [true,false]) {
    const table = first ? {primary: failure, backup: assert.fail} : {primary: no, backup: failure}
    assert.throws(() => run(data, grant(3), table), e => {
      assert(e instanceof PublicationError)
      assert.match(e.cause.message, reason)
      assert.deepEqual(e.receipt, expected(null,3,first ? [null] : [false,null]))
      assert(Object.isFrozen(e.receipt.attempts) && Object.isFrozen(e.receipt.sent))
      return true
    })
  }
}
const pick = selectCertified([pair, pair], [4], grant(1))
assert.deepEqual(pick.run(data, backup), expected(2,1,[false]))
for (const key of ['reversed','default']) {
  assert.throws(() => selectCertified([pair, candidate(key)], [4], short), /ports differ/)
}
const legacy = checked('default')
assert(!Object.hasOwn(legacy.quote, 'ports'))
assert.deepEqual(legacy(data, grant(2)), {status: 4, sent: packet, spent: 1, remaining: 1})

const packed = checked('packed', [4], ['--packed'])
assert.deepEqual(packed([0,1,127,255], args(packed,2,0,255), backup),
                 expected(4,2,[false,true],[0,1,127,255]))
const single = checked('single', [4], [])
assert.throws(() => single(data, args(single,1,0,255), {}), /port/)
assert.deepEqual(single([1,2,3,4], args(single,1,0,255), {constructor: no}).attempts,
                 [{port:'constructor', accepted:false}])
const pipeline = checked('pipeline', [4,2], [])
assert.equal(pipeline.quote.source.calls, 3)
assert.deepEqual(pipeline([[7,2,0,1],[7,2]], args(pipeline,3,2),
                          {primary:no, backup:no, archive:yes}), expected(4,3,[false,false,true],[7,2]))
const many = checked('many', [4], [])
const names16 = Array.from({length:16}, (_, i) => 'p' + i)
assert.deepEqual(many.quote.ports, names16)
const sinks = Object.fromEntries(names16.map((name, i) => [name, i === 15 ? yes : no]))
for (const credits of [15,16]) {
  const r = many([1,2,3,4], args(many,credits,0,255), sinks)
  assert.deepEqual([r.status,r.spent,r.remaining], [credits === 16 ? 4 : 2,credits,0])
  assert.deepEqual(r.attempts.map(x => x.port), names16.slice(0,credits))
}

const out = dir + '/alarms'
function cli(...options) {
  return spawnSync(process.execPath, ['tools/plugin.mjs', dir + '/pair.wasm', data.join(','),
    ...grant(2).map(String), ...options, '--certify', pair.source, '--words', '80,4'], {encoding:'utf8'})
}
assert.deepEqual(JSON.parse(cli('--refuse').stdout), expected(3,2,[false,false]))
assert.deepEqual(JSON.parse(cli('--decline','primary,backup','--write',out).stdout),
                 expected(3,2,[false,false]))
assert(!existsSync(out))
assert.deepEqual(JSON.parse(cli('--decline','primary','--write',out).stdout), accepted)
assert.deepEqual([...readFileSync(out)], packet)
const failed = cli('--write',out)
assert.equal(failed.status, 2)
assert.match(failed.stderr, /one call credit/)
for (const csv of ['missing','primary,primary','primary,']) assert.equal(cli('--decline',csv).status, 2)
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lorenz", type=Path, default=ROOT / ".lake/build/bin/lorenz")
    cli = parser.parse_args().lorenz.resolve()
    node = shutil.which("node")
    if not node:
        print("Skipping publication port host checks because Node is unavailable")
        return
    with TemporaryDirectory() as folder:
        tmp = Path(folder)
        for lib in ("alarms.lorlib", "decode-frame.lorlib", "summarize.lorlib"):
            shutil.copy(EX / lib, tmp)
        pair = "to primary else backup"
        for key, program, ports in [
                ("pair", "alarms", pair), ("reversed", "alarms", "to backup else primary"),
                ("default", "alarms", ""), ("packed", "readings", pair),
                ("single", "readings", "to constructor"),
                ("many", "readings", "to " + " else ".join(f"p{i}" for i in range(16))),
                ("pipeline", "framed-payout", pair + " else archive")]:
            text = (EX / (program + ".lor")).read_text()
            src = tmp / (key + ".lor")
            src.write_text(text.replace("publish with", f"publish {ports} with") if ports else text)
            flags = ["--packed"] if key == "packed" else []
            subprocess.run([cli, "compile", src, tmp / (key + ".wasm"), *flags],
                           cwd=ROOT, stdout=subprocess.DEVNULL, check=True, timeout=15)
        subprocess.run([node, "--input-type=module", "-e", HOST, tmp], cwd=ROOT,
                       env=dict(os.environ, LORENZ=str(cli)), check=True, timeout=30)
    print("Checked named publication order, credit exhaustion, aborts and host selection")


if __name__ == "__main__":
    main()
