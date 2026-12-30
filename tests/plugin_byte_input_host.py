"""Check byte readers and full-width publication through the Node host."""
import argparse
import os
from pathlib import Path
from struct import pack
import subprocess
from tempfile import TemporaryDirectory

import plugin_readers
import source
from plugin_meter import MASK
from plugin_readers import node
from plugins import EX, NODE, ROOT, expect, invoke

PAIR = """stream join(mut array out, array a, array b, word salt) steps infer {
  for x in a { emit out x + salt; }
  for y in b { emit out y + 256; }
}
plugin join upto (5,2) accept 1
  publish to primary else backup with quota(Calls);
"""

HOST = r"""
import assert from 'node:assert/strict'
import {readFileSync, writeFileSync} from 'node:fs'
import {load, loadCertified} from './tools/plugin.mjs'

const [dir, src, hist] = process.argv.slice(1)
const binary = key => readFileSync(dir + '/' + key + '.wasm')
const flags = ['--byte-input', '--pages', '1']
function grant(run) {
  const {steps, cells, frames, calls} = run.quote.source
  return [steps, cells, frames, calls]
}
const bytes = binary('decode'), xs = readFileSync(dir + '/input')
const checked = loadCertified(bytes, src, [xs.length], flags)
const raw = load(bytes), args = grant(checked), q = checked.quote
assert.equal(q.inputElementBytes, 1)
assert.equal(q.outputElementBytes, 4)
assert(!Object.hasOwn(q, 'elementBytes'))
assert.equal(q.source.cells, 2*xs.length)
assert.equal(q.guest.pages, 1)
for (const bad of [[], ['--packed'], ['--byte-input','--packed']]) {
  assert.throws(() => loadCertified(bytes, src, [xs.length], bad))
}

const trap = length => ({length, get 0() { assert.fail('read on denial') }})
const denied = {status:0, sent:null, spent:0, remaining:1}
const values = [0xffffffff,256,7]
for (const run of [raw, checked]) {
  for (const i of [0,1,2]) {
    const short = args.slice()
    short[i]--
    assert.deepEqual(run(trap(xs.length), short, assert.fail), denied)
  }
  const all = Array(xs.length).fill(127)
  assert.deepEqual(run(all, args).sent, all)
  assert.equal(run([...all.slice(1),128], args, assert.fail).status, 1)
  assert.deepEqual(run(xs, args).sent, values)
  assert.deepEqual(run([...xs], args, () => false), {status:3, sent:values, spent:1, remaining:0})
}
for (const bad of [-1,1.5,256,0xffffffff]) assert.throws(() => raw([bad], args), /word|byte/)
assert.deepEqual(raw([0], args).sent, [0])

// The last bin ends exactly at the page boundary. Reinitialization
// must clear the high bytes left by the last call.
const n = 64512
const count = loadCertified(binary('hist'), hist, [n], flags)
assert.equal(count.quote.source.cells, n + 256)
assert.equal(count.quote.guest.pages, 1)
for (const key of [255,0,255]) {
  const bins = Array(256).fill(0)
  bins[key] = n
  assert.deepEqual(count(Buffer.alloc(n,key), grant(count)).sent, bins)
}

// The second reader starts at byte five. Scratch starts at byte eight,
// even if today's request fills only part of each reader.
const pair = binary('pair'), salt = 0xffffffff
const join = loadCertified(pair, dir + '/pair.lor', [5,2], [...flags, '--words', String(salt)])
const full = [...grant(join),salt]
assert.equal(join.quote.source.cells, 17)
const input = [[0,1,2,254,255], Uint8Array.of(254,255)]
const expected = [salt,0,1,253,254,510,511]
const routes = {
  primary(payload) { payload.fill(0); return false },
  backup(payload) { assert.deepEqual(payload, expected); return true }
}
const short = full.slice()
short[1]--
assert.equal(join([trap(5),trap(2)], short, routes).status, 0)
assert.deepEqual(join(input, full, routes), {status:4, sent:expected, spent:2, remaining:0,
  attempts:[{port:'primary', accepted:false},{port:'backup', accepted:true}]})
const again = load(pair)
const first = {primary:() => true, backup:assert.fail}
assert.deepEqual(again(input, full, first).sent, expected)
assert.equal(again([trap(1),trap(3)], full, first).status, 0)
assert.deepEqual(again([[7],[255]], full, first).sent, [6,511])

// A stale checker might report either old layout for these same bytes.
const {inputElementBytes, outputElementBytes, ...word} = q
process.env.LORENZ = dir + '/replay'
for (const [quote, options, error] of [
  [word, [], /element size/], [{...word,elementBytes:1}, ['--packed'], /element size/],
  [word, flags, /invalid/], [q, [], /invalid/],
  [{...q,outputElementBytes:1}, flags, /invalid/], [{...q,elementBytes:1}, flags, /invalid/]
]) {
  writeFileSync(process.env.LORENZ, '#!/usr/bin/env node\nconsole.log(' +
    JSON.stringify(JSON.stringify(quote)) + ')\n', {mode:0o700})
  assert.throws(() => loadCertified(bytes, src, [xs.length], options), error)
}
"""


def check(tmp):
    src, hist, pair = EX / "unvarint.lor", EX / "byte-histogram.lor", tmp / "pair.lor"
    pair.write_text(PAIR)
    flags = ("--byte-input", "--pages", 1)
    for key, path in [("decode", src), ("hist", hist), ("pair", pair)]:
        invoke("compile", path, tmp / (key + ".wasm"), *flags)
    batch, out = tmp / "input", tmp / "words"
    batch.write_bytes(bytes.fromhex("ff ff ff ff 0f 80 02 07"))
    subprocess.run([NODE, "--input-type=module", "-e", HOST, tmp, src, hist],
                   cwd=ROOT, env=dict(os.environ, LORENZ=str(source.CLI)), check=True, timeout=20)

    wasm = tmp / "decode.wasm"
    grant = (MASK, 16, 1, 1)
    assert node(wasm, "--bytes", batch, *grant, "--write", out)["status"] == 3
    assert not out.exists()
    receipt = node(wasm, "--bytes", batch, *grant, "--write-u32le", out, "--certify", src, *flags)
    assert receipt == dict(status=4, sent=[MASK, 256, 7], spent=1, remaining=0)
    assert out.read_bytes() == pack("<3I", MASK, 256, 7)
    expect("--u32le", node(wasm, "--u32le", batch, *grant, reject=True))
    expect("byte", node(wasm, "256", *grant, reject=True))

    left, right = tmp / "left", tmp / "right"
    left.write_bytes(bytes([7]))
    right.write_bytes(bytes([255]))
    args = [MASK, MASK, 1, 2, MASK, "--decline", "primary", "--certify", pair, *flags]
    joined = node(tmp / "pair.wasm", "--bytes", left, "--reader-bytes", right, *args)
    assert joined == node(tmp / "pair.wasm", "7", "--reader", "255", *args)
    assert (joined["status"], joined["sent"], joined["spent"]) == (4, [6, 511], 2)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lorenz", type=Path, default=ROOT / ".lake/build/bin/lorenz")
    source.CLI = plugin_readers.CLI = parser.parse_args().lorenz.resolve()
    if NODE:
        with TemporaryDirectory() as folder:
            check(Path(folder))
        print("Checked byte readers, aligned word publication, fallback and dirty reuse")
    else:
        print("Skipping byte input host checks because Node is unavailable")
