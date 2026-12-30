"""Choose between a frequency table and repeated scans before reading either input."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]

CHECK = r"""
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {selectCertified, PublicationError} from './tools/plugin.mjs'

function candidate(name) {
  const source = 'examples/plugins/' + name + '.lor'
  return {source, bytes: readFileSync(process.argv[1] + '/' + name + '.wasm')}
}
const table = candidate('frequencies'), scan = candidate('frequencies-scan')
const both = [table, scan]
const events = [0, 1, 1, 63, 63, 63, 0xffffffff, ...Array(57).fill(7)]
const input = [events, [1, 63, 7]]
const full = [1773, 134, 1, 1]
const choose = (grant = full, limits) => selectCertified(both, [64, 3], grant, limits)

// Count guest instances only. The host also instantiates a memoryless gate.
let guests = 0
WebAssembly.Instance = new Proxy(WebAssembly.Instance, {
  construct(target, args) {
    const instance = Reflect.construct(target, args)
    if (instance.exports.memory) guests++
    return instance
  }
})
assert.equal(choose([1772, 133, 1, 1]), null) // neither fits both dimensions
assert.equal(choose([1773, 134, 0, 1]), null)
assert.equal(choose(full, {ops: 4058}), null)
assert.equal(guests, 0)
const selected = choose()
assert.equal(guests, 1)
assert(Object.isFrozen(selected) && Object.isFrozen(selected.quote.guest))
assert.deepEqual([selected.index, selected.quote.guest.ops], [0, 4059])
assert.equal(choose([1773, 70, 1, 1]).index, 1)
assert.equal(choose(full, {frames: 1}).index, 1)
assert.equal(choose(full, {ops: 4059}).index, 0)
assert.equal(selectCertified([table, table], [64, 3], full).index, 0)
for (const key of ['ops','pages','frames','bytes','locals','stack','control']) {
  const cap = selected.quote.guest[key] - 1
  assert.equal(selectCertified([table], [64, 3], full, {[key]: cap}), null)
}

// Two queries favor a scan unless only the table fits the step grant.
const two = selectCertified(both, [64, 2], full)
assert.deepEqual([two.index, two.quote.guest.ops], [1, 2965])
assert.deepEqual(two.run([events, [1, 63]]).sent, [2, 3])
assert.equal(selectCertified(both, [64, 2], [863, 132, 1, 1]).index, 0)
assert.deepEqual(selectCertified(both, [0, 0], [9, 0, 1, 1]).run([[], []]).sent, [])

// Validation, quota and host decisions all terminate the selected invocation.
let attempts = 0, reads = 0
const refuse = () => { attempts++; return false }
const queries = [1, 63, 7]
Object.defineProperty(queries, 0, {get() { reads++; return 1 }})
assert.deepEqual(selected.run([events, queries], refuse),
  {status: 3, sent: [2, 3, 57], spent: 1, remaining: 0})
assert.deepEqual([attempts, reads], [1, 1])
assert.equal(selected.run([events, [1, 64, 7]], refuse).status, 1)
assert.equal(choose([1773, 134, 1, 0]).run(input, refuse).status, 2)
assert.equal(attempts, 1)
assert.throws(() => selected.run(input, () => { attempts++; throw Error('sink') }),
  e => e instanceof PublicationError && e.receipt.spent === 1)
assert.equal(attempts, 2)
assert.deepEqual(selected.run(input).sent, [2, 3, 57])
assert.deepEqual(selected.run([events, [63, 0, 1]]).sent, [3, 1, 2])
assert.throws(() => selected.run([events, []]), /lengths differ/)
assert.throws(() => selected.run([events, [1, 63, 2**32]]), /32-bit/)

// An invalid loser aborts the request even when it could never win.
const before = guests
const bad = c => selectCertified([table, c], [64, 3], [869, 134, 1, 1])
assert.throws(() => bad({...scan, bytes: scan.bytes.subarray(1)}))
assert.throws(() => bad({...scan, source: table.source}))
assert.throws(() => bad(candidate('payout-lengths')), /signature/) // missing scalar
assert.throws(() => bad(candidate('readings'))) // different reader count
assert.throws(() => bad({...scan, options: '--pages 1'}))
assert.throws(() => bad({...scan, options: ['--missing']}))
assert.throws(() => selectCertified(both, [64, -1], full), /32-bit/)
assert.throws(() => selectCertified(both, [64, 129], full), /exceeds plugin limit/)
for (const limits of [{op: 5000}, {pages: -1}, {ops: Infinity}, {bytes: 1.5}, null, []])
  assert.throws(() => choose(full, limits))
for (const args of [[1], [-1, 1, 1, 1], [1, 2**32, 1, 1], [1, 1, 1, 0.5]])
  assert.throws(() => choose(args))
assert.equal(guests, before)

// Calls reuse a private image and grant. Only input contents vary between runs.
const readings = candidate('readings')
const args = [114, 6, 1, 1, 10, 80], sizes = [3]
const read = selectCertified([readings], sizes, args)
assert.equal(read.quote.wordCount, 2)
assert.deepEqual(read.quote.words, [10, 80])
const withWords = s => selectCertified([{...readings, options: ['--words', s]}], sizes, args)
assert.throws(() => withWords('10,81'), /conflicting/)
assert.deepEqual(withWords('010,80').quote, read.quote)
args.fill(0)
sizes.fill(0)
readings.bytes.fill(0)
assert.deepEqual(read.run([10, 40, 80]).sent, [10, 40, 80])
assert.equal(read.run([10, 40, 81]).status, 1)
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lorenz", type=Path, default=ROOT / ".lake/build/bin/lorenz")
    cli = parser.parse_args().lorenz.resolve()
    node = shutil.which("node")
    if not node:
        print("Skipped the certified host selector because Node is unavailable")
        return
    with TemporaryDirectory() as folder:
        for name in ("frequencies", "frequencies-scan", "readings", "payout-lengths"):
            src = ROOT / "examples/plugins" / (name + ".lor")
            subprocess.run([cli, "compile", src, Path(folder) / (name + ".wasm")],
                           stdout=subprocess.DEVNULL, check=True, timeout=10)
        subprocess.run([node, "--input-type=module", "-e", CHECK, folder], cwd=ROOT,
                       env=dict(os.environ, LORENZ=str(cli)), timeout=30, check=True)
    print("Checked certified plugin selection, guest ceilings and single publication")


if __name__ == "__main__":
    main()
