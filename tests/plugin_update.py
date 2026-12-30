"""Check pending output updates against independent reads, writes and grants."""
from itertools import product
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from plugin_chain import compare, compile_checked as compile_chain
from plugin_meter import MASK
from plugin_readers import compile_checked, request_ops
from plugins import EX, NODE, engine, expect, invoke


HIST = EX / "histogram.lor"
LIMIT = 8192
GUARDED = """stream guarded(mut array dst, array input, word i, word keep) steps infer {
  emit dst 7;
  finish dst 1;
  emit dst 11;
  emit dst 13;
  finish dst 0;
  emit dst 17;
  let hit = i;
  update dst[hit] as old = old + hit + 1 into hit;
  finish dst keep;
  emit dst hit;
}
plugin guarded upto 4 accept 1 publish with quota(Calls);
"""


def histogram(xs):
    out = [0] * len(xs)
    for x in xs:
        if x < len(xs):
            out[x] += 1
    return out


def dynamic(tmp):
    wasm = tmp / "histogram.wasm"
    meter, bill = compile_checked(HIST, wasm, 1, ("--pages", 1, "--ops", 500000), LIMIT)
    assert request_ops(HIST, wasm, [4096]) <= 250000
    # Exercise the whole page through both the CLI and raw engines.
    zeros = ",".join(["0"] * LIMIT)
    trace = invoke("trace", HIST, "--wasm", wasm, zeros, 13*LIMIT+10, 2*LIMIT, 1, 1)
    expect("sent=[" + str(LIMIT) + ",0" * (LIMIT-1) + "]", trace)
    rows, replies = [], []

    def check(xs, full):
        n = len(xs)
        price = (13*n + 10, 2*n, None)
        reads = [(0, 4*i) for i in range(n)]
        writes = [4*(LIMIT+i) for i in range(n)]
        for i, x in enumerate(xs):
            reads.append((0, 4*i))
            if x < n:
                addr = 4*(LIMIT+x)
                reads.append((-1, addr))
                writes.append(addr)
        for r, seen in compare(HIST, wasm, (), meter, bill, rows, replies, [xs], [],
                               price, histogram(xs), full=full, trace=full, pending=True):
            assert seen == reads and (r.loads, r.stores) == (len(reads), len(writes))
        if meter and full:
            stored = []
            meter.run(xs, [n, *price[:2], 1, 1], limit=bill["ops"], writes=stored, pending=True)
            assert stored == writes

    for xs in ([], [0], [2, 0, 2, 9], [0, 0, 0, 3], [1 << 30, MASK, 2]):
        check(xs, True)
    if meter or NODE:
        for n in range(5):
            for xs in product((0, 1, 3, MASK), repeat=n):
                check(list(xs), False)
        check([LIMIT-1] * LIMIT, False)
        check([0] * LIMIT, False)
    if NODE:
        assert engine(wasm, rows) == replies
    print(f"Checked {len(rows)} histogram requests")


def guard(tmp):
    src, wasm = tmp / "guarded.lor", tmp / "guarded.wasm"
    for old, new, why in [("update dst", "update input", "requires the stream destination"),
                          ("as old", "as hit", "duplicate stream name"),
                          ("into hit", "into i", "not writable stream state"),
                          ("emit dst hit", "emit dst old", "unknown word 'old'")]:
        src.write_text(GUARDED.replace(old, new))
        expect(why, invoke("check", src, reject=True))
    src.write_text(GUARDED)
    meter, bill = compile_checked(src, wasm, 1, limit=4)
    rows, replies = [], []
    # Position zero is committed. Position two still physically holds a
    # discarded word. A large index must be tested before the byte shift.
    for i, keep in product((0, 1, 2, 3, (1 << 30) + 1, MASK), (0, 1)):
        hit = int(i == 1)
        out = [7] + ([19 if hit else 17] if keep else []) + [hit]
        for r, seen in compare(src, wasm, (), meter, bill, rows, replies, [[]], [i, keep],
                               (35, 5, None), out, pending=True):
            assert seen == [(-1, 20)] * hit and r.stores == 5 + hit
    if NODE:
        assert engine(wasm, rows) == replies
    check_bytes(src, wasm)
    print(f"Checked {len(rows)} guarded requests")


def twice(tmp):
    # The producer and consumer use distinct scratch arrays. On underflow
    # a bin wraps to 2^32-1 and the consumer must treat it as a miss.
    src, wasm = tmp / "twice.lor", tmp / "twice.wasm"
    src.write_text("""stream bump(mut array dst, array keys) steps infer {
  emit dst 1;
  emit dst 2;
  let ok = 0;
  for x in keys { update dst[x] as old = old - 1 into ok; }
}
plugin bump upto 8 accept 1 then bump accept 1 publish with quota(Calls);
""")
    meter, bill = compile_chain(src, wasm, 1, 1, 5, 8, 8)
    rows, replies = [], []

    def bump(xs, reader, base, addresses):
        bins = [1, 2]
        for i, x in enumerate(xs):
            addresses.append((reader, 4*i))
            if x < 2:
                bins[x] = (bins[x] - 1) & MASK
                addresses.append((-1, base + 4*x))
        return bins

    for xs in ([], [0], [0, 1, 3], [0, 0, 1, MASK], [1]*8):
        addresses = []
        middle = bump(xs, 0, 32, addresses)
        out = bump(middle, 1, 64, addresses)
        price = (10*len(xs)+44, len(xs)+4, 2)
        for r, seen in compare(src, wasm, (), meter, bill, rows, replies, [xs], [],
                               price, out, pending=True):
            assert seen == addresses and r.stores == 4 + sum(i == -1 for i, _ in addresses)
    if NODE:
        assert engine(wasm, rows) == replies
    print(f"Checked {len(rows)} two-stage updates")


DIRTY = """
import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
const code = readFileSync(process.argv[1]);
const calls = [];
const {instance} = await WebAssembly.instantiate(code, {lorenz: {
  publish(addr, n) {
    calls.push(Array.from(new Uint32Array(memory.buffer, addr, n)));
    return 1;
  }
}});
const {run, memory} = instance.exports;
const words = new Uint32Array(memory.buffer);
words.fill(0xfeedface);
assert.equal(run(0,35,5,1,1,1,0), 4);
assert.deepEqual(calls, [[7,1]]);
assert.deepEqual(Array.from(words.slice(4,7)), [7,1,13]);
const before = words.slice();
assert.equal(run(0,35,4,1,1,1,1), 0);
assert.deepEqual(words, before);
assert.equal(run(0,35,5,1,1,2,1), 4);
assert.deepEqual(calls, [[7,1],[7,17,0]]);
assert.deepEqual(words.slice(7), before.slice(7));
assert.deepEqual(words.slice(0,4), before.slice(0,4));
"""


def check_bytes(src, wasm):
    if NODE:
        subprocess.run([NODE, "--input-type=module", "-e", DIRTY, wasm], check=True, timeout=10)
    # Each edit is valid Wasm. Change the lower or upper bound, combine
    # them incorrectly, read another region or store one position higher.
    data = wasm.read_bytes()
    gate = bytes([0x4f, 0x20, 12, 0x20, 10, 0x49, 0x71])
    store = bytes([0x6a, 0x36, 2, 16])
    load = bytes([0x28, 2, 16])
    bad = wasm.with_name("changed.wasm")
    for token, i, b in ((gate, 0, 0x4d), (gate, 5, 0x4d), (gate, 6, 0x72),
                        (load, 2, 0), (store, 3, 20)):
        assert data.count(token) == 1
        bad.write_bytes(data.replace(token, token[:i] + bytes([b]) + token[i+1:]))
        invoke("certify", src, bad, reject=True)


def main():
    with TemporaryDirectory() as folder:
        tmp = Path(folder)
        dynamic(tmp)
        guard(tmp)
        twice(tmp)


if __name__ == "__main__":
    main()
