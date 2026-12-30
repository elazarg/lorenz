"""Certify replacement providers against one unchanged owning client."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
FRAME = "examples/owners/frame.lorlib"
OLD = "lib/framing.lorlib"
FAST = "examples/owners/framing-fast.lorlib"

HOST = r"""
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {dense, loadOwner} from './tools/owner.mjs'

const [dir, source, old, fast] = process.argv.slice(1)
const original = readFileSync(dir + '/original.wasm'), updated = readFileSync(dir + '/updated.wasm')
const load = (bytes, replace, same) =>
  loadOwner(bytes, source, {name: 'frame', upto: 4096, length: 3, replace, same})
const swap = [[old, fast]], copy = dir + '/copy.lorlib'
const base = load(original), next = load(updated, swap)
assert.deepEqual(load(original, [[old, old]], true).quote, base.quote)
assert.deepEqual(load(updated, [[old, copy], [copy, fast]]).quote, next.quote)
assert.throws(() => load(original, swap), /invalid Lorenz WebAssembly/)
assert.throws(() => load(updated), /invalid Lorenz WebAssembly/)
assert.throws(() => load(updated, swap, true), /cannot prove identical admission/)

for (const bad of [
  null, 'old', [old, fast], [null], [[old]], [[old, fast, '--same']], [new Array(2)],
  [['', fast]], [[old, ' ']], [[old, 3]], [['--owner', fast]], [[old, '--same']], [[old, '\0']]
]) {
  assert.throws(() => load(original, bad), TypeError)
}
assert.throws(() => load(original, [], true), TypeError)
assert.throws(() => load(original, swap, 'false'), TypeError)

// Hold the payload and cells fixed. The faster implementation admits a
// smaller logical step grant. Each binary also needs its own outer quote.
const raw = [42, 0, 7], wire = [42, 0, 0, 7, 0, 1]
assert(next.quote.source.steps < base.quote.source.steps)
for (const [run, fuel] of [[base, 93], [next, 65]]) {
  const input = dense(raw), q = run.quote.source
  assert(Object.isFrozen(run.quote) && Object.isFrozen(q) && Object.isFrozen(run.quote.guest))
  for (const [steps, grant, status] of [
    [fuel, {...q, steps: q.steps-1}, 0], [fuel-1, q, 1]
  ]) {
    const r = run(input, [steps, 12, 2], grant, assert.fail)
    assert.deepEqual([r.status, r.spent, r.owner], [status, 0, null])
    assert.deepEqual(input.read(), raw)
  }
  const r = run(input, [fuel, 12, 2], q)
  assert.deepEqual([r.status, r.spent, r.offer.tag], [4, 1, 'left'])
  assert.deepEqual(r.sent, [...wire, 1, 6, fuel, 0, 12, 5, 2, 2])
  assert.deepEqual(r.owner.read(), wire)
  assert.throws(() => input.read(), /moved/)
}

// Each call fits the original transport grant.
const right = next(dense(raw), [65, 10, 2], base.quote.source)
assert.deepEqual(right.sent, [6, 3, 65, 5, 6, 2, 2, 2])
const retry = next(right.owner.compact(), [88, 11, 2], base.quote.source)
assert.deepEqual(retry.sent, [...wire, 1, 6, 88, 0, 11, 4, 2, 2])
assert.deepEqual(retry.owner.read(), wire)
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lorenz", type=Path, default=ROOT / ".lake/build/bin/lorenz")
    cli = parser.parse_args().lorenz.resolve()
    node = shutil.which("node")
    if not node:
        print("Skipping owner replacement host checks because Node is unavailable")
        return
    with TemporaryDirectory() as folder:
        tmp = Path(folder)
        shutil.copyfile(ROOT / OLD, tmp / "copy.lorlib")
        for name, flags in (("original", ()), ("updated", ("--replace", OLD, FAST))):
            subprocess.run([cli, "compile", FRAME, tmp / (name + ".wasm"),
                            "--owner", "frame", "--upto", "4096", *flags],
                           cwd=ROOT, stdout=subprocess.DEVNULL, check=True, timeout=15)
        subprocess.run([node, "--input-type=module", "-e", HOST, tmp, FRAME, OLD, FAST],
                       cwd=ROOT, env=dict(os.environ, LORENZ=str(cli)), timeout=30, check=True)
    print("Checked owner replacement order, certification and grant thresholds")


if __name__ == "__main__":
    main()
