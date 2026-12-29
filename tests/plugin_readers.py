"""Exercise separate immutable inputs, admission before staging and the host ABI."""
import json
from pathlib import Path
import random
import shutil
import subprocess
from tempfile import TemporaryDirectory

from plugin_meter import MASK, Module
from plugins import EX, NODE, ROOT, WABT, engine, expect, invoke, report

PAYOUT = EX / "payout.lor"
ORIGINAL = EX / "summarize.lorlib"
REPLACEMENT = EX / "summarize-once.lorlib"
SWAP = ("--replace", ORIGINAL, REPLACEMENT)
TRIPLE = """stream join(mut array dst, array a, array b, array c, word tag) returns word steps infer {
  for x in a { emit dst x; }
  for x in b { emit dst x; }
  for x in c { emit dst x; }
  emit dst len(a);
  emit dst len(b);
  emit dst len(c);
  emit dst tag;
  return 1;
}
plugin join upto 512 publish with quota(Calls);
"""


def wire(readers):
    args = []
    for xs in readers:
        if args:
            args.append("--reader")
        args.append(",".join(map(str, xs)) or "-")
    return args


def node(wasm, *args, reject=False):
    p = subprocess.run([NODE, ROOT / "tools/plugin.mjs", wasm, *map(str, args)],
                       capture_output=True, text=True, timeout=10)
    if reject:
        assert p.returncode and not p.stdout, (p.stdout, p.stderr)
        return p.stderr
    assert not p.returncode, p.stderr
    return json.loads(p.stdout)


def payout(batch, policy, control):
    if len(batch) % 2 or len(policy) % 2:
        return None
    caps, sums = {}, {}
    for key, cap in zip(policy[::2], policy[1::2]):
        caps.setdefault(key, cap)
    for key, amount in zip(batch[::2], batch[1::2]):
        sums[key] = sums.get(key, 0) + amount
        if not amount or sums[key] > caps.get(key, 0):
            return None
    if sum(sums.values()) != control:
        return None
    return [x for pair in sums.items() for x in pair]


def batches():
    yield [501, 2500, 733, 1200, 501, 700], [501, 3200, 733, 1200], 4400
    yield [501, 2500, 733, 1200, 501, 700], [501, 3199, 733, 1200], 4400
    yield [7, 2], [1, 10, 7, 2], 2
    yield [7, 2], [1, 10], 2  # The previous call left a matching row in memory.
    yield [7, 2], [], 2
    yield [MASK-1, 5], [0, 10], 5  # Adding the batch length to this ID wraps to zero.
    yield [501, 0], [501, 5], 0
    yield [0, MASK, 0, 1], [0, MASK], MASK
    yield [0, 1], [0, MASK], 2
    yield [], [], 0
    yield [MASK, MASK], [MASK, MASK], MASK
    yield [MASK, MASK, MASK, 1], [MASK, MASK], 0
    yield [0, 2], [0, 1, 0, 2], 2
    yield [0, 2], [0, 2, 0, 1], 2
    yield [0, 2], [0, 2, 7], 2
    yield [7, 1], [0, 0] * 255 + [7, 1], 1
    rng = random.Random(731)
    for i in range(80):
        ids = rng.sample(range(100), rng.randrange(1, 10))
        batch = [x for _ in range(rng.randrange(1, 12))
                 for x in (rng.choice(ids), rng.randrange(1, 32))]
        policy = [v for key in ids for v in (key, rng.randrange(20, 120))]
        control = sum(batch[1::2])
        if i % 7 == 0:
            batch[0] = 101
        if i % 7 == 1:
            batch.pop()
        if i % 7 == 2:
            control += 1
        yield batch, policy, control


def compile_checked(source, wasm, readers, extra=()):
    text = invoke("compile", source, wasm, *extra)
    assert text == invoke("certify", source, wasm, *extra)
    expect(f"scratch_offset={4 * readers * 512} ", text)
    bill = report(text)
    assert bill["pages"] == 1 and bill["bytes"] == wasm.stat().st_size
    meter = Module(wasm.read_bytes()) if WABT else None
    if meter:
        assert (meter.readers, meter.locals, meter.pages) == (readers, bill["locals"], bill["pages"])
    return meter, bill


def compare_meter(meter, bill, readers, args, ack, status, payload, text=None):
    if not meter:
        return
    lengths = list(map(len, readers))
    assert meter.readers == len(lengths)
    raw = [lengths[0], *args[:4], *lengths[1:], *args[4:]]
    result = meter.run(readers, raw, ack, limit=bill["ops"])
    assert result.stack <= bill["stack"] and result.control <= bill["control"]
    assert (result.status, result.sent) == (status, payload)
    if status == 0:
        assert result.loads == result.stores == 0
    if text:
        expect(f"ops={result.ops} stack={result.stack} control={result.control}", text)


def check_payout(tmp, extra=()):
    wasm = tmp / ("new.wasm" if extra else "payout.wasm")
    meter, bill = compile_checked(PAYOUT, wasm, 2, extra)
    rows, replies = [], []
    for index, (batch, policy, total) in enumerate(batches()):
        b, p = len(batch), len(policy)
        n = max(b, p)
        steps, cells = 31*n*n + 37*n + 31, b+p+n
        payload = payout(batch, policy, total)
        if index < 16:
            expect(f"steps<={steps} cells<={cells} frames<=1", invoke("price", PAYOUT, b, p, *extra))
        grants = [(steps, cells, 1, 1, True)]
        if index < 5:
            grants += [(steps-1, cells, 1, 1, True), (steps, cells-1, 1, 1, True),
                       (steps, cells, 0, 1, True), (steps, cells, 1, 0, True),
                       (steps, cells, 1, 2, False)]
        for work, room, depth, calls, ack in grants:
            denied = work < steps or room < cells or not depth
            status = 0 if denied else 1 if payload is None else 2 if not calls else 4 if ack else 3
            sent = payload if status >= 3 else None
            spent = int(sent is not None)
            args = [work, room, depth, calls, total]
            rows.append(([batch, policy], args, ack))
            replies.append(dict(status=status, sent=sent, spent=spent, remaining=calls-spent))
            text = None
            if index < 16:
                text = invoke("trace", PAYOUT, *wire([batch, policy]), *args,
                              *([] if ack else ["--refuse"]), *extra)
                value = "none" if sent is None else json.dumps(sent, separators=(",", ":"))
                expect(f"status={status} sent={value} spent={spent} remaining={calls-spent}", text)
            compare_meter(meter, bill, [batch, policy], args, ack, status, sent, text)
    if NODE:
        assert engine(wasm, rows) == replies
    if extra:
        invoke("certify", PAYOUT, wasm, reject=True)
        print(f"Checked {len(rows)} payout requests with a replacement provider")
        return rows, replies
    binary = wasm.read_bytes()
    for token, edit in [
            (b"run2", b"run3"),
            (b"\x20\x05\x49\x04\x7f", b"\x20\x00\x49\x04\x7f"),  # maximum
            (b"\x20\x05\x4f\x0d\x01", b"\x20\x00\x4f\x0d\x01"),  # loop bound
            (b"\x28\x02\x80\x10", b"\x28\x02\x84\x10")]:  # policy offset
        assert token in binary
        bad = tmp / "wrong.wasm"
        bad.write_bytes(binary.replace(token, edit, 1))
        if shutil.which("wasm-validate"):
            subprocess.run(["wasm-validate", bad], check=True)
        invoke("certify", PAYOUT, bad, reject=True)
        if NODE and token in (b"run2", b"\x20\x05\x49\x04\x7f"):
            node(bad, "-", "--reader", "-", 31, 0, 1, 1, 0, reject=True)
    print(f"Checked {len(rows)} payout requests and four invalid binaries")
    return rows, replies


def host_guards(wasm):
    # Accessing a single element before all gates pass would throw.
    source = """
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {load} from './tools/plugin.mjs'
const run = load(readFileSync(process.argv[1]))
const trap = [1]
Object.defineProperty(trap, 0, {get() { throw Error('unexpected input read') }})
const max = 0xffffffff
for (const lengths of [[trap, [], Array(max)], [Array(max), trap, []], [[], Array(max), trap]]) {
  assert.equal(run(lengths, [max, max, 1, 1, 0]).status, 0)
}
for (const args of [[25,8,1,1,0], [26,7,1,1,0], [26,8,0,1,0]]) {
  assert.equal(run([trap, [], []], args).status, 0)
}
const args = [26, 8, 1, 2, 99]
assert.throws(() => run([[], []], args), /input arrays/)
assert.throws(() => run([[], [], []], args.slice(1)), /arguments/)
const result = run([[], [1], []], args, payload => {
  assert.deepEqual(payload, [1, 0, 1, 0, 99])
  assert.ok(Object.isFrozen(payload))
  assert.throws(() => run([[], [], []], args), /reenter/)
  return false
})
assert.equal(result.status, 3)
assert.equal(result.remaining, 1)
"""
    subprocess.run([NODE, "--input-type=module", "-e", source, wasm], cwd=ROOT, check=True, timeout=10)


def check_files(tmp, source, wasm):
    files = [tmp / name for name in ("a", "b", "c")]
    for path, data in zip(files, [b"\x00", b"\xff\x02", b""]):
        path.write_bytes(data)
    paths = ["--bytes", files[0], "--reader-bytes", files[1], "--reader-bytes", files[2]]
    args = [35, 13, 1, 1, 9]
    expected = [0, 255, 2, 1, 2, 0, 9]
    text = invoke("trace", source, *paths, *args)
    assert text == invoke("trace", source, *wire([[0], [255, 2], []]), *args)
    expect("status=4 sent=[0,255,2,1,2,0,9]", text)
    invoke("run", source, "--bytes", files[0], "--reader", "-", "--reader", "-", *args, reject=True)
    if NODE:
        destination = tmp / "published"
        assert node(wasm, *paths, *args, "--write", destination)["status"] == 4
        assert destination.read_bytes() == bytes(expected)
        destination.write_bytes(b"keep")
        assert node(wasm, *paths, *args, "--write", destination)["status"] == 3
        assert destination.read_bytes() == b"keep"
        assert node(wasm, *paths, *args, "--refuse")["status"] == 3
        assert node(wasm, *paths, *args[:-1], MASK, "--write", tmp / "nonbyte")["status"] == 3
        assert not (tmp / "nonbyte").exists()
        node(wasm, "--bytes", files[0], "--reader", "-", "--reader", "-", *args, reject=True)
        node(wasm, "-", "--reader-bytes", files[1], "--reader", "-", *args, reject=True)

    # The final length alone denies admission. Never read its contents.
    with files[-1].open("wb") as f:
        f.truncate(MASK)
        expect("ops=20 ", invoke("trace", source, *paths, *args))
        if NODE:
            assert node(wasm, *paths, *args)["status"] == 0
        f.truncate(MASK + 1)
        invoke("run", source, *paths, *args, reject=True)
        if NODE:
            node(wasm, *paths, *args, reject=True)


def check_triple(tmp):
    source, wasm = tmp / "join.lor", tmp / "join.wasm"
    source.write_text(TRIPLE)
    meter, bill = compile_checked(source, wasm, 3)
    invoke("price", source, 2, 1, reject=True)
    invoke("price", source, 2, 1, 4, 2, reject=True)
    invoke("run", source, "-", "--reader", "-", 17, 4, 1, 1, 0, reject=True)
    for readers in (([], [], []), ([11], [22, 23], []), ([], [0], [MASK, 5, 6]),
                    ([2, 3, 4, 5], [8], [0, MASK])):
        lengths = list(map(len, readers))
        n = max(lengths)
        steps, cells = 9*n + 17, sum(lengths) + 3*n + 4
        expect(f"steps<={steps} cells<={cells} frames<=1", invoke("price", source, *lengths))
        args = [*wire(readers), steps, cells, 1, 1, 42]
        expected = [*sum(readers, []), *lengths, 42]
        text = invoke("trace", source, *args)
        expect("status=4 sent=" + json.dumps(expected, separators=(",", ":")), text)
        compare_meter(meter, bill, list(readers), args[-5:], True, 4, expected, text)
        if NODE:
            assert node(wasm, *args)["sent"] == expected
    for i in range(3):
        readers = [[], [], []]
        readers[i] = [1]*513
        args = [*wire(readers), MASK, MASK, 1, 1, 0]
        text = invoke("trace", source, *args)
        expect("ops=20 ", text)
        compare_meter(meter, bill, readers, args[-5:], True, 0, None, text)
        if meter:
            lengths = [0, 0, 0]
            lengths[i] = MASK
            raw = [lengths[0], MASK, MASK, 1, 1, *lengths[1:], 0]
            r = meter.run([[], [], []], raw)
            assert (r.status, r.ops, r.loads, r.stores) == (0, 20, 0, 0)
        if NODE:
            assert node(wasm, *args)["status"] == 0
    if NODE:
        host_guards(wasm)
    check_files(tmp, source, wasm)
    print("Checked three reader positions, admission and file publication")


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        expect("identical admission gates", invoke("relink", PAYOUT, ORIGINAL, REPLACEMENT))
        old = check_payout(Path(folder))
        assert check_payout(Path(folder), SWAP) == old
        check_triple(Path(folder))
