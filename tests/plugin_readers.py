"""Exercise separate immutable inputs, admission before staging and the host ABI."""
import json
import os
from pathlib import Path
import random
import shutil
import subprocess
from tempfile import TemporaryDirectory

from plugin_meter import MASK, Module
from source import CLI
from plugins import EX, NODE, ROOT, WABT, engine, expect, invoke, report

PAYOUT = EX / "payout.lor"
LENGTHS = EX / "payout-lengths.lor"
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
                       capture_output=True, text=True, timeout=10, env=dict(os.environ, LORENZ=str(CLI)))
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


def compile_checked(source, wasm, readers, extra=(), limit=512):
    text = invoke("compile", source, wasm, *extra)
    assert text == invoke("certify", source, wasm, *extra)
    expect(f"scratch_offset={4 * readers * limit} ", text)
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


def payout_price(source, b, p):
    if source == LENGTHS:
        return 21*b*b + 10*b*p + 37*b + 31, 2*b+p
    n = max(b, p)
    return 31*n*n + 37*n + 31, b+p+n


def request_ops(source, wasm, ns, extra=()):
    raw = ",".join(map(str, ns))
    text = invoke("certify", source, wasm, *extra, "--lengths", raw)
    cap = int(text.split("guest_ops<=")[1])
    assert cap <= report(text)["ops"]
    return cap


def checked_host(tmp, wasm, cap):
    # Certify against a private copy, then change both caller-owned inputs
    # to the loader. Only the certified lengths may reach the input reader.
    program = """
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {loadCertified} from './tools/plugin.mjs'
const [path, src, cap] = process.argv.slice(1)
const lengths = [4, 128]
const bytes = readFileSync(path)
const run = loadCertified(bytes, src, lengths, ['--request-ops', cap, '--pages', '1'])
bytes.fill(0)
lengths.reverse()
const table = [1, 5, 2, 8, ...Array(124).fill(0)]
const args = [5635, 136, 1, 1, 9]
const trap = Array(128)
Object.defineProperty(trap, 0, {get() { throw Error('unexpected read') }})
let calls = 0
const send = () => { ++calls; return true }
assert.throws(() => run([trap, [1,2,3,4]], args, send), /lengths differ/)
assert.equal(run([[1,2,2,7], trap], [5634, ...args.slice(1)], send).status, 0)
assert.equal(run([[1,6,2,3], table], args, send).status, 1)
assert.deepEqual(run([[1,2,2,7], table], args, send).sent, [1,2,2,7])
assert.deepEqual(run([[2,7,1,2], table], args, send).sent, [2,7,1,2])
assert.equal(calls, 2)
"""
    subprocess.run([NODE, "--input-type=module", "-e", program, wasm, LENGTHS, str(cap)],
                   cwd=ROOT, check=True, timeout=10, env=dict(os.environ, LORENZ=str(CLI)))
    batch, policy, output = (tmp / name for name in ("batch", "policy", "checked-output"))
    batch.write_bytes(bytes([1, 2, 2, 7]))
    policy.write_bytes(bytes([1, 5, 2, 8] + [0] * 124))
    args = ("--bytes", batch, "--reader-bytes", policy, 5635, 136, 1, 1, 9,
            "--write", output, "--certify", LENGTHS, "--request-ops")
    expect("--request-ops allows", node(wasm, *args, cap-1, reject=True))
    new = tmp / "payout-lengths-once.wasm"
    optimized = request_ops(LENGTHS, new, [4, 128], SWAP)
    assert optimized < 12175 < cap
    expect("--request-ops allows", node(new, *args, optimized-1, *SWAP, reject=True))
    node(new, *args, 20000, reject=True)  # Wrong source
    invalid = tmp / "trailing.wasm"
    invalid.write_bytes(wasm.read_bytes() + b"\\x00")
    node(invalid, *args, cap, reject=True)
    assert not output.exists()
    assert node(wasm, *args, cap)["status"] == 4
    assert output.read_bytes() == batch.read_bytes()
    output.unlink()
    expect("--request-ops allows", node(wasm, *args, 12175, reject=True))
    assert node(new, *args, 12175, *SWAP)["status"] == 4
    assert output.read_bytes() == batch.read_bytes()
    print("Checked host binding to submitted bytes, reader lengths and a request cap")


def check_requests(tmp):
    wasm = tmp / "payout-lengths.wasm"
    opts = ["--lengths", "4,128"]
    small = request_ops(LENGTHS, wasm, [4, 128])
    # Pipes may split the input and trailing data must never be ignored.
    for data, status in [(wasm.read_bytes(), 0), (b"", 1), (wasm.read_bytes() + bytes(65536), 1)]:
        p = subprocess.run([CLI, "certify", LENGTHS, "-", *opts], input=data, capture_output=True, timeout=10)
        assert p.returncode == status and bool(p.stdout) == (status == 0), p.stderr
    if NODE:
        checked_host(tmp, wasm, small)
    large = request_ops(LENGTHS, wasm, [128, 4])
    assert request_ops(LENGTHS, wasm, [0, 512]) < small < large
    assert request_ops(LENGTHS, wasm, [512, 512]) == report(invoke("target", LENGTHS))["ops"]
    exact = [*opts, "--request-ops", small]
    fixed = tmp / "limited.wasm"
    assert invoke("target", LENGTHS, *exact) == invoke("compile", LENGTHS, fixed, *exact)
    assert fixed.read_bytes() == wasm.read_bytes()
    expect("guest_ops<=" + str(small), invoke("certify", LENGTHS, wasm, *exact))
    for args, msg in [
            ([*opts, "--request-ops", small-1], "--request-ops allows"),
            (["--lengths", "128,4", "--request-ops", small], "--request-ops allows"),
            ([*opts, "--ops", small], "plugin exceeds target limits"),
            (["--request-ops", small], "requires --lengths"),
            (["--lengths", "4"], "expected 2"),
            (["--lengths", "4,513"], "exceeds plugin limit"),
            ([*opts, *opts], "duplicate --lengths"),
            ([*exact, "--request-ops", small], "duplicate --request-ops")]:
        expect(msg, invoke("certify", LENGTHS, wasm, *args, reject=True))
    bad = tmp / "over.wasm"
    invoke("compile", LENGTHS, bad, *opts, "--request-ops", small-1, reject=True)
    assert not bad.exists()
    expect("requires a plugin", invoke("target", EX.parent / "ingest.lor", *opts, reject=True))
    print("Checked per-request ceilings, unchanged bytes and independent module limits")


def check_payout(tmp, source, extra=()):
    wasm = tmp / (source.stem + ("-once.wasm" if extra else ".wasm"))
    meter, bill = compile_checked(source, wasm, 2, extra)
    rows, replies = [], []
    for index, (batch, policy, total) in enumerate(batches()):
        b, p = len(batch), len(policy)
        steps, cells = payout_price(source, b, p)
        payload = payout(batch, policy, total)
        if index < 16:
            expect(f"steps<={steps} cells<={cells} frames<=1", invoke("price", source, b, p, *extra))
        cap = request_ops(source, wasm, [b, p], extra) if index < 16 else bill['ops']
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
                text = invoke("trace", source, *wire([batch, policy]), *args,
                              *([] if ack else ["--refuse"]), *extra)
                value = "none" if sent is None else json.dumps(sent, separators=(",", ":"))
                expect(f"status={status} sent={value} spent={spent} remaining={calls-spent}", text)
            compare_meter(meter, dict(bill, ops=cap), [batch, policy], args, ack, status, sent, text)
    if NODE:
        assert engine(wasm, rows) == replies
    print(f"Checked {len(rows)} requests for {wasm.name}")
    if source == LENGTHS:
        invoke("certify", PAYOUT, wasm, *extra, reject=True)
    if extra:
        invoke("certify", source, wasm, reject=True)
    if extra or source == LENGTHS:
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
    return rows, replies


def check_prices(tmp):
    src, lib, alt = (tmp / f for f in ("pairs.lor", "pairs.lorlib", "other.lorlib"))
    src.write_text('use "pairs.lorlib"; plugin pairs upto 64 publish with quota(Calls);')
    provider = """export pairs;
stream pairs(mut array dst, array keys, array values) returns word
    budget steps %s width %s {
  for x in keys { emit dst x; for y in values { emit dst y; } }
  return 1;
}
"""
    # Each metric independently uses either the maximum or the two lengths.
    named = "len(keys)*(4+3*len(values))+3"
    width = "len(keys)+len(values)*len(keys)"
    readers = [[1, 2], [4, 5, 6]]
    payload = [1, 4, 5, 6, 2, 4, 5, 6]
    for work, steps in (("n*(4+3*n)+3", 46), (named, 33)):
        for space, cells in (("n+n*n", 17), (width, 13)):
            code = provider % (work, space)
            lib.write_text(code)
            wasm = tmp / f"pairs-{steps}-{cells}.wasm"
            meter, bill = compile_checked(src, wasm, 2, limit=64)
            expect(f"steps<={steps} cells<={cells} frames<=1", invoke("price", src, 2, 3))
            rows = []
            for s, c, status in ((steps, cells, 4), (steps-1, cells, 0), (steps, cells-1, 0)):
                args = [s, c, 1, 1]
                text = invoke("trace", src, *wire(readers), *args)
                expect(f"status={status} ", text)
                compare_meter(meter, bill, readers, args, True, status, payload if status else None, text)
                rows.append((readers, args, True))
            if NODE:
                exact, short_work, short_space = engine(wasm, rows)
                assert exact["sent"] == payload and short_work["status"] == short_space["status"] == 0
            if work == named or space == width:
                # The swapped provider is valid in isolation. It agrees at
                # every (n,n), yet needs more work or space at (2,3).
                alt.write_text(code.replace("array keys, array values", "array values, array keys"))
                reason = "pass price" if work == named else "width"
                expect(reason + " unproved", invoke("relink", src, lib, alt, reject=True))

    alt.write_text(code.replace("keys", "ids").replace("values", "data"))
    expect("identical admission gates", invoke("relink", src, lib, alt))
    expect("steps<=33 cells<=13", invoke("price", src, 2, 3, "--replace", lib, alt))
    invoke("price", src, 0, 65, reject=True)
    large = [[], [9]*65]
    args = [MASK, MASK, 1, 1]
    text = invoke("trace", src, *wire(large), *args)
    expect("status=0 ", text)
    compare_meter(meter, bill, large, args, True, 0, None, text)
    if NODE:
        assert node(wasm, *wire(large), *args)["status"] == 0

    for work, space, message in [
            (named.replace("values", "keys"), width, "pass step estimate"),
            (named, width.replace("keys", "values"), "width estimate"),
            (named, "len(dst)", "expected a reader"),
            ("len(missing)", width, "expected a reader"),
            (named + "+n", width, "use either"),
            (named, width + "+bits(n)", "use either"),
            ("*".join(["(len(keys)+len(values))"]*24), width, "work limit"),
            (named + "+4294967295", width, "step budget exceeds")]:
        lib.write_text(provider % (work, space))
        expect(message, invoke("target", src, reject=True))
    # A client can pay for a larger quote without losing the dependence
    # on each length. A swap may rename both readers and lower its price.
    base = provider % (named + "+2", width + "+1")
    lib.write_text(base)
    alt.write_text((provider % (named, width)).replace("keys", "ids").replace("values", "data"))
    expect("admission preserved", invoke("relink", src, lib, alt))
    expect("steps<=33 cells<=13", invoke("price", src, 2, 3, "--replace", lib, alt))
    fixed = ('use "pairs.lorlib"; plugin pairs(a, b) upto 64 '
             'budget steps len(a)*(4+3*len(b))+5 width len(a)+len(a)*len(b)+1 '
             'publish with quota(Calls);')
    src.write_text(fixed)
    expect("identical admission gates", invoke("relink", src, lib, alt))
    for extra in ((), ("--replace", lib, alt)):
        expect("steps<=35 cells<=14", invoke("price", src, 2, 3, *extra))
        binary = tmp / ("fixed-alt.wasm" if extra else "fixed.wasm")
        compile_checked(src, binary, 2, extra, 64)
        if NODE:
            args = [[35, 14], [34, 14], [35, 13]]
            results = engine(binary, [[readers, [s, c, 1, 1], True] for s, c in args])
            assert [r["status"] for r in results] == [4, 0, 0]
    for old, new, message in [
            ("(a, b)", "(a, a)", "duplicate plugin reader"),
            ("(a, b)", "(b, a)", "pass step estimate"),
            ("(a, b)", "(a)", "expected"),
            ("(a, b)", "(a, b, c)", "expected"),
            ("len(b)", "len(c)", "expected a reader"),
            ("len(a)+len(a)", "len(b)+len(a)", "width estimate"),
            ("+5 width", "+4 width", "pass step estimate"),
            ("+1 publish", " publish", "width estimate")]:
        src.write_text(fixed.replace(old, new))
        expect(message, invoke("check", src, reject=True))
    print("Checked four reader price combinations, pinned gates, replacement and rejected bounds")


def check_publication_errors(tmp):
    """A downstream failure can occur after the upstream call was spent."""
    if not NODE:
        return
    receive, gather = tmp / "receive.wasm", tmp / "gather.wasm"
    invoke("compile", EX / "receive.lor", receive)
    invoke("compile", EX / "gather.lor", gather)
    program = """
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {loadCertified, PublicationError} from './tools/plugin.mjs'

const read = loadCertified(readFileSync(process.argv[1]), 'examples/plugins/receive.lor', [4])
const lookup = loadCertified(readFileSync(process.argv[2]), 'examples/plugins/gather.lor', [3,2])
const wire = [2,1,0,1], table = [100,200,300]
const first = [43,8,1,1], second = [23,7,1,1]
const forward = keys => lookup([table, keys], second).status === 4

function check(error, sent, remaining) {
  assert.ok(error instanceof PublicationError)
  assert.deepEqual(error.receipt, {status: null, sent, spent: 1, remaining})
  assert.ok(Object.isFrozen(error.receipt))
  assert.ok(Object.isFrozen(error.receipt.sent))
  assert.throws(() => { error.receipt = null }, TypeError)
  return error.cause
}

function failure(input, publish, sent) {
  try {
    read(input, first, publish)
  } catch (error) {
    return check(error, sent, 0)
  }
  assert.fail('expected a publication error')
}

// Both wires have four words. The escaped zero yields only one key.
assert.equal(read(wire, first, forward).status, 4)
const mismatch = failure([0,0,0,1], forward, [0])
assert.match(mismatch.message, /input lengths differ/)
assert.ok(!(mismatch instanceof PublicationError))
assert.throws(() => forward([0]), e =>
  !(e instanceof PublicationError) && /input lengths differ/.test(e.message))

// When the downstream callback itself throws, both attempts count.
const original = new Error('delivery failed')
let attempted
const nested = failure(wire, keys => lookup([table, keys], [23,7,1,2], payload => {
  attempted = payload
  throw original
}), [2,1])
assert.equal(check(nested, [300,200], 1), original)
assert.equal(nested.receipt.sent, attempted)

const reentry = failure(wire, () => read(wire, first), [2,1])
assert.match(reentry.message, /reenter/)
for (const reply of [() => 1, async () => true]) {
  const cause = failure(wire, reply, [2,1])
  assert.ok(cause instanceof TypeError)
  assert.match(cause.message, /synchronous Boolean/)
}
assert.deepEqual(read(wire, first, () => false),
  {status: 3, sent: [2,1], spent: 1, remaining: 0})
assert.equal(read(wire, first, forward).status, 4)
"""
    subprocess.run([NODE, "--input-type=module", "-e", program, receive, gather], cwd=ROOT,
                   check=True, timeout=10, env=dict(os.environ, LORENZ=str(CLI)))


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
        tmp = Path(folder)
        for client in (PAYOUT, LENGTHS):
            expect("identical admission gates", invoke("relink", client, ORIGINAL, REPLACEMENT))
            old = check_payout(tmp, client)
            assert check_payout(tmp, client, SWAP) == old
        check_requests(tmp)
        check_publication_errors(tmp)
        check_prices(tmp)
        check_triple(tmp)
