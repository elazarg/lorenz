"""Run a framed packet through a retry and into a second certified owner."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

from owner_stream import MASK, default_frame, samples

ROOT = Path(__file__).resolve().parents[1]
FRAME = "examples/owners/frame.lorlib"
CODEC = "experiments/review/owners/cases.lorlib"

HOST = r"""
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {dense, loadOwner} from './tools/owner.mjs'

const [dir, frameSource, codec, defaultSource] = process.argv.slice(1)
const packet = readFileSync(dir + '/packet')
const wire = xs => xs.flatMap(x => x === 0 ? [0,0] : [x]).concat(0,1)
const raw = [...packet], expected = wire(raw)
const frameBytes = readFileSync(dir + '/frame.wasm')
const frame = loadOwner(frameBytes, frameSource,
                        {name: 'frame', upto: 4096, length: raw.length})
const encode = loadOwner(readFileSync(dir + '/encodeFrom.wasm'), codec,
                         {name: 'encodeFrom', upto: 4096, length: expected.length})
assert.equal(frame.quote.ownerABI, 'rewrite-v2')
assert.equal(encode.quote.ownerABI, 'rewrite-v1')

// Prime the guest with a longer frame. Its tail and speculative writes
// must stay private when the next reservation returns the original packet.
const input = dense(packet)
packet.set([0,0,215])
const warm = frame(dense(packet), [98,13,2])
assert.deepEqual(warm.owner.read(), wire([...packet]))
const attempts = []
function submit(owner, fuel, cells, accept = true) {
  return frame(owner, [fuel,cells,2], frame.quote.source, offer => {
    attempts.push(offer.data)
    return accept
  })
}
function check(r, tag, data, gates) {
  assert.deepEqual([r.status, r.spent, r.offer.tag, r.owner.capacity], [4,1,tag,data.length])
  assert.deepEqual(r.owner.read(), data)
  const packet = tag === 'left' ? [...data, 1] : [6]
  assert.deepEqual(r.sent, [...packet, data.length, ...gates])
  const usage = ['steps','cells','frames'].map(k => r.offer.usage[k])
  assert.deepEqual(usage.flatMap(g => [g.peak,g.refund]), gates)
}

// A refusal spends one credit but keeps the original frozen snapshot.
// The guest sends no payload words, even after speculative writes.
const refused = submit(input, 93, 10, false)
assert.deepEqual([refused.status, refused.spent, refused.owner], [3,1,null])
assert.deepEqual(refused.sent, [6,3,93,5,6,2,2,2])
assert.deepEqual(input.read(), raw)
assert(Object.isFrozen(refused.offer.data))
const right = submit(input, 93, 10)
check(right, 'right', raw, [93,5,6,2,2,2])
assert.strictEqual(right.offer.data, refused.offer.data)
assert.throws(() => input.read(), /moved/)
assert.throws(() => submit(right.owner, 93, 10), /compact/)
const again = right.owner.compact()
// One more cell enables a retry but the original step grant cannot pay for it.
const denied = submit(again, 93, 11)
assert.deepEqual([denied.status, denied.spent, denied.offer, denied.owner], [1,0,null,null])
assert.deepEqual(attempts, [raw, raw])
assert.deepEqual(again.read(), raw)
const retry = submit(again, 130, 11)
check(retry, 'left', expected, [130,0,11,4,2,2])
assert.throws(() => again.read(), /moved/)
const direct = submit(dense(raw), 93, 12)
check(direct, 'left', expected, [93,0,12,5,2,2])
assert.deepEqual(attempts, [raw, raw, expected, expected])
assert.deepEqual(warm.owner.read(), wire([...packet]))

// Restage exactly the initialized frame, without any receipt words.
const deltas = expected.map((x, i) => (x - (i ? expected[i-1] : 0)) >>> 0)
const encoded = encode(retry.owner.compact(), [67,7,2,0])
assert.throws(() => retry.owner.read(), /moved/)
assert.deepEqual(encoded.owner.read(), deltas)

// With identical logical grants, the capped call retains the zeros.
// Restage those same words for the default call, which can grow past 4096.
const bytes = readFileSync(dir + '/default.wasm')
for (const [n, [steps, cells, depth]] of JSON.parse(readFileSync(0, 'utf8'))) {
  const options = {name: 'frame', upto: 4096, length: n}
  const capped = loadOwner(frameBytes, frameSource, options)
  const run = loadOwner(bytes, defaultSource, options)
  const zeros = new Array(n).fill(0), data = wire(zeros)
  const kept = capped(dense(zeros), [steps, cells, depth])
  assert.deepEqual([kept.status, kept.offer.tag, kept.sent.length], [4, 'right', 8])
  const input = kept.owner.compact()
  const short = run(input, [steps-1, cells, depth], run.quote.source, assert.fail)
  assert.deepEqual([short.status, short.spent, short.sent, short.owner], [1,0,null,null])
  assert.deepEqual(input.read(), zeros)
  const full = run(input, [steps, cells, depth])
  check(full, 'left', data, [steps, 0, cells, cells-data.length-1, 2, 2])
  assert.notStrictEqual(full.owner, input)
  assert.throws(() => input.read(), /moved/)
}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lorenz", type=Path, default=ROOT / ".lake/build/bin/lorenz")
    cli = parser.parse_args().lorenz.resolve()
    node = shutil.which("node")
    if not node:
        print("Skipping owner stream host checks because Node is unavailable")
        return
    with TemporaryDirectory() as folder:
        tmp = Path(folder)
        (tmp / "packet").write_bytes(bytes([42, 0, 7]))
        expanded = default_frame(tmp)
        for file, name, source in (("frame", "frame", FRAME), ("encodeFrom", "encodeFrom", CODEC),
                                   ("default", "frame", expanded)):
            subprocess.run([cli, "compile", source, tmp / (file + ".wasm"),
                            "--owner", name, "--upto", "4096"], cwd=ROOT,
                           stdout=subprocess.DEVNULL, check=True, timeout=15)
        grants = [(len(xs), args) for xs, args, packet in samples("frame", MASK) if packet]
        subprocess.run([node, "--input-type=module", "-e", HOST, tmp, FRAME, CODEC, expanded],
                       input=json.dumps(grants), text=True,
                       cwd=ROOT, env=dict(os.environ, LORENZ=str(cli)), timeout=30, check=True)
    print("Checked compacted transfers and framing with capped and default stream calls")


if __name__ == "__main__":
    main()
