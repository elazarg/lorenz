"""Exercise the packed byte ABI at both ends of a full Wasm page."""
import argparse
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import plugin_readers
import source
from plugin_readers import node
from plugin_records import CSV
from plugins import EX, NODE, ROOT, expect, invoke

HOST = r"""
import assert from 'node:assert/strict'
import {readFileSync, writeFileSync} from 'node:fs'
import {load, loadCertified} from './tools/plugin.mjs'

const [dir, src, suffix] = process.argv.slice(1)
const bytes = readFileSync(dir + '/paths.wasm'), xs = readFileSync(dir + '/batch')
const n = xs.length, args = [25*n+17, 2*n, 1, 1, Number(suffix)]
const run = loadCertified(bytes, src, [n], ['--packed', '--pages', '1'])
assert.equal(run.quote.elementBytes, 1)
assert.equal(run.quote.guest.pages, 1)
assert.deepEqual(run.quote.source, {steps: args[0], cells: 65536, frames: 1, calls: 1})
assert.throws(() => loadCertified(bytes, src, [n]))

const guard = length => ({length, get 0() { assert.fail('denial read a byte') }})
const denied = {status: 0, sent: null, spent: 0, remaining: 1}
for (const i of [0, 1, 2]) {
  const short = args.slice()
  short[i]--
  assert.deepEqual(run(guard(n), short, assert.fail), denied)
}
const unbound = load(bytes)
assert.deepEqual(unbound(guard(n+1), args, assert.fail), denied)
assert.deepEqual(unbound(Buffer.from('a.txt\0b.csv\0'), args).sent, [...Buffer.from('b.csv\0')])
for (const bad of [-1, 1.5, 256, 0xffffffff]) {
  assert.throws(() => unbound([bad, 0], args, assert.fail), /word|byte/)
}
const accepted = {status: 4, sent: [...xs], spent: 1, remaining: 0}
assert.deepEqual(run([...xs], args), accepted)
assert.deepEqual(run(xs, args, () => false), {...accepted, status: 3})
xs[n-1] = 65
assert.deepEqual(run(xs, args, assert.fail), {status: 1, sent: null, spent: 0, remaining: 1})

// A word quote with the same length and module size disagrees with both
// an explicit packed request and the runBytes export.
const replay = {...run.quote}
delete replay.elementBytes
process.env.LORENZ = dir + '/replay'
writeFileSync(process.env.LORENZ, '#!/usr/bin/env node\nconsole.log(' +
  JSON.stringify(JSON.stringify(replay)) + ')\n', {mode: 0o700})
assert.throws(() => loadCertified(bytes, src, [n], ['--packed']), /invalid or unrepresentable/)
assert.throws(() => loadCertified(bytes, src, [n]), /element size/)
"""


def check(tmp):
    src, wasm = EX / "paths32.lor", tmp / "paths.wasm"
    flags = ("--packed", "--pages", 1)
    invoke("compile", src, wasm, *flags)
    raw = b"\xffab.csv\0"*4096
    assert len(raw) == 32768
    batch, out = tmp / "batch", tmp / "selected"
    batch.write_bytes(raw)
    subprocess.run([NODE, "--input-type=module", "-e", HOST, tmp, src, str(CSV)],
                   cwd=ROOT, env=dict(os.environ, LORENZ=str(source.CLI)), check=True, timeout=20)

    # Each byte consumes one cell. The suffix argument still needs all 32 bits.
    grant = [25*len(raw)+17, 2*len(raw), 1, 1, CSV]
    request = ["--bytes", batch, *grant, "--write", out, "--certify", src, *flags]
    assert node(wasm, *request) == dict(status=4, sent=list(raw), spent=1, remaining=0)
    assert out.read_bytes() == raw
    expect("--u32le", node(wasm, "--u32le", batch, *grant, reject=True))
    expect("byte", node(wasm, "256,0", *grant, reject=True))

    # Distinct reader bases, an unpaired tail and unsigned high bytes.
    zip_src, zip_wasm = EX / "interleave-lengths.lor", tmp / "zip.wasm"
    invoke("compile", zip_src, zip_wasm, *flags)
    reply = node(zip_wasm, "0,254,1", "--reader", "255,3", 19, 9, 1, 1,
                 "--certify", zip_src, *flags)
    assert reply == dict(status=4, sent=[0, 255, 254, 3], spent=1, remaining=0)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lorenz", type=Path, default=ROOT / ".lake/build/bin/lorenz")
    source.CLI = plugin_readers.CLI = parser.parse_args().lorenz.resolve()
    if NODE:
        with TemporaryDirectory() as folder:
            check(Path(folder))
        print("Checked packed array and file inputs, full-page publication and denial")
    else:
        print("Skipping packed host checks because Node is unavailable")
