"""Cross-check two private Wasm passes, their shared gate and one host call."""
import json
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

from plugin_meter import MASK, Module, Result
from plugin_meter_test import reject
from plugin_readers import SWAP as PAYOUT_SWAP, batches, node, payout, request_ops, wire as inputs
from plugins import EX, NODE, ROOT, SWAP, WABT, engine, expect, invoke, report, wire as frame
from source import CLI

CLIENT = EX / "framed-payout.lor"

# The producer writes two words but retains only the first. Its private
# flag occupies local 5, also the index of the wrapper's saved length.
FIXTURE = """(module
  (import "lorenz" "publish" (func (param i32 i32) (result i32)))
  (memory (export "memory") 1 1)
  (global (export "scratch") i32 (i32.const 32))
  (func (export "run") (param i32 i32 i32 i32 i32) (result i32) (local i32)
    local.get 0 i32.const 4 i32.gt_u if i32.const 0 return end
    local.get 1 i32.const 3 i32.lt_u if i32.const 0 return end
    local.get 2 i32.const 4 i32.lt_u if i32.const 0 return end
    local.get 3 i32.eqz if i32.const 0 return end
    local.get 0 local.get 1 local.get 2 local.get 3 local.get 4 call 2
    local.set 5 i32.eqz if i32.const 1 return end
    local.get 5 local.get 1 local.get 2 local.get 3 local.get 4 call 3)
  (func (param i32 i32 i32 i32 i32) (result i32 i32) (local i32)
    i32.const 0 i32.const 0 i32.load local.tee 5 i32.store offset=16
    i32.const 4 i32.const 55 i32.store offset=16
    local.get 5 i32.const 1)
  (func (param i32 i32 i32 i32 i32) (result i32)
    i32.const 0 i32.const 0 i32.load offset=16 i32.store offset=32
    local.get 4 i32.eqz if i32.const 2 return end
    i32.const 32 local.get 0 call 0 if i32.const 4 return end
    i32.const 3 return))"""


def fixture(tmp):
    def assemble(wat):
        return subprocess.check_output(["wat2wasm", "-", "--output=-"], input=wat.encode())

    data = assemble(FIXTURE)
    meter = Module(data)
    assert (meter.readers, meter.cut, meter.arity, meter.locals, meter.scratch) == (1, 1, 5, 12, 32)
    args = [1, 3, 4, 1, 1]
    # 15 gates, 6 per dispatch, 10 producer, 3 validity, 13 consumer.
    assert meter.run([7], args) == Result(4, [7], 53, 5, 1, 2, 3)
    assert meter.run([7], args, False) == Result(3, [7], 53, 5, 1, 2, 3)
    assert meter.run([7], [*args[:4], 0]) == Result(2, None, 49, 5, 1, 2, 3)
    assert meter.run([0], args) == Result(1, None, 36, 5, 1, 1, 2)
    assert meter.run([], [MASK, *args[1:]]) == Result(0, None, 6, 2, 1, 0, 0)
    try:
        meter.run([7], args, limit=52)
    except RuntimeError as error:
        assert "measurement limit" in str(error)
    else:
        raise AssertionError("lost an operation across helper calls")
    for old, new, reason in [
            ("i32.const 0 i32.load offset=16", "i32.const 4 i32.load offset=16", "outside initialized"),
            ("local.get 5 i32.const 1)", "local.get 5 i32.const 3)", "intermediate length"),
            ("i32.load offset=16", "i32.load", "other pass"),
            ("i32.store offset=16", "i32.store offset=32", "outside scratch"),
            ("i32.store offset=32", "i32.store offset=16", "outside scratch"),
            ("i32.const 32 local.get 0 call", "i32.const 16 local.get 0 call", "publication")]:
        assert old in FIXTURE
        bad = Module(assemble(FIXTURE.replace(old, new, 1)))
        reject(lambda: bad.run([7], args), reason)
    # Exercise unsigned addresses without reserving a 4 GiB Node memory.
    for high in (0x80000000, 0xfffffffc):
        wat = FIXTURE.replace("1 1)", "65536 65536)").replace("i32.const 32", f"i32.const {high}")
        sparse = Module(assemble(wat.replace("offset=32", f"offset={high}")))
        assert sparse.scratch == high and sparse.run([7], args).sent == [7]
    if NODE:
        wasm = tmp / "fixture.wasm"
        wasm.write_bytes(data)
        assert node(wasm, 7, *args[1:]) == dict(status=4, sent=[7], spent=1, remaining=0)
    print("Checked hand-counted calls, private locals and the retained intermediate prefix")


def compile_checked(source, wasm, readers, cut, arity, limit, extent, extra=()):
    text = invoke("compile", source, wasm, *extra)
    assert text == invoke("certify", source, wasm, *extra)
    start = 4 * readers * limit
    scratch = start + 4 * extent
    expect(f"scratch_offset={scratch} intermediate_offset={start} guest_frames=2", text)
    bill = report(text)
    assert bill["bytes"] == wasm.stat().st_size and bill["pages"] == 1
    meter = Module(wasm.read_bytes()) if WABT else None
    if meter:
        assert (meter.chain, meter.cut, meter.readers, meter.arity) == (True, cut, readers, arity)
        assert (meter.scratch, meter.input_limit) == (scratch, limit)
        assert (meter.locals, meter.pages) == (bill["locals"], bill["pages"])
    return meter, bill


def grants(steps, cells, full):
    yield steps, cells, 1, 1, True
    if full:
        yield steps - 1, cells, 1, 1, True
        if cells:
            yield steps, cells - 1, 1, 1, True
        yield steps, cells, 0, 1, True
        yield steps, cells, 1, 0, True
        yield steps, cells, 1, 2, False


def compare(source, wasm, extra, meter, bill, rows, replies, readers, params,
            price, payload, *, full=True, trace=True, pending=False, priced=False):
    steps, cells, middle = price
    lengths = list(map(len, readers))
    data = readers[0] if len(readers) == 1 else readers
    cap = bill["ops"]
    if trace:
        options = (*extra, "--words", ",".join(map(str, params))) if priced else extra
        text = invoke("price", source, *lengths, *options)
        extra_room = "" if middle is None else f" intermediate<={middle}"
        expect(f"steps<={steps} cells<={cells} frames<=1 Calls<=1" + extra_room, text)
        cap = request_ops(source, wasm, lengths, options)
    for work, room, depth, calls, ack in grants(steps, cells, full):
        denied = work < steps or room < cells or not depth
        status = 0 if denied else 1 if payload is None else 2 if not calls else 4 if ack else 3
        sent = payload if status >= 3 else None
        spent = int(sent is not None)
        args = [work, room, depth, calls, *params]
        rows.append((data, args, ack))
        replies.append(dict(status=status, sent=sent, spent=spent, remaining=calls-spent))
        if trace:
            text = invoke("trace", source, "--wasm", wasm, *inputs(readers), *args,
                          *([] if ack else ["--refuse"]), *extra)
            value = "none" if sent is None else json.dumps(sent, separators=(",", ":"))
            expect(f"status={status} sent={value} spent={spent} remaining={calls-spent}", text)
        if meter:
            raw = [lengths[0], *args[:4], *lengths[1:], *params]
            loads = []
            r = meter.run(data, raw, ack, limit=cap, reads=loads, pending=pending)
            assert (r.status, r.sent) == (status, sent)
            assert r.stack <= bill["stack"] and r.control <= bill["control"]
            if trace:
                expect(f"ops={r.ops} stack={r.stack} control={r.control}", text)
            if denied:
                assert r.loads == r.stores == 0
            else:
                yield r, loads


def check_payout(tmp, extra=()):
    wasm = tmp / ("payout-" + (extra[-1].stem if extra else "base") + ".wasm")
    meter, bill = compile_checked(CLIENT, wasm, 2, 1, 7, 512, 512, extra)
    rows, replies = [], []
    for i, (batch, policy, total) in enumerate(batches()):
        xs = frame(batch)
        n, p = len(xs), len(policy)
        price = (21*n*n + 10*n*p + 45*n + 40, 3*n+p, n)
        payload = payout(batch, policy, total)
        for r, reads in compare(CLIENT, wasm, extra, meter, bill, rows, replies, [xs, policy],
                                [total], price, payload, full=i in (0, 1, 9), trace=i < 16):
            assert reads[:n] == [(0, 4*j) for j in range(n)]
            assert all(k in (1, 2) and 0 <= j < 4*(p if k == 1 else len(batch)) for k, j in reads[n:])
            if payload is not None:
                assert r.stores == len(batch) + len(payload)
            if i == 0:
                # The alternate provider skips the second lookup for 501.
                assert (r.loads, r.stores) == (33 if extra == PAYOUT_SWAP else 40, 10)
    # A truncated frame can leave a nonempty intermediate. The policy
    # must stay untouched, even when no publication credits remain.
    for raw, policy, status in [([8, 0], [8, 1], 1), ([8]*513, [], 0), ([], [8]*513, 0)]:
        for calls in [0, 1]:
            args = [MASK, MASK, 1, calls, 0]
            rows.append(([raw, policy], args, True))
            replies.append(dict(status=status, sent=None, spent=0, remaining=calls))
            text = invoke("trace", CLIENT, *inputs([raw, policy]), *args, *extra)
            expect(f"status={status} sent=none spent=0 remaining={calls}", text)
            if meter:
                loads = []
                r = meter.run([raw, policy], [len(raw), *args[:4], len(policy), 0], reads=loads)
                assert (r.status, r.sent) == (status, None)
                assert (loads, r.stores) == (([(0, 0), (0, 4)], 1) if status else ([], 0))
                expect(f"ops={r.ops} stack={r.stack} control={r.control}", text)
    if NODE:
        assert engine(wasm, rows) == replies
    if extra:
        invoke("certify", CLIENT, wasm, reject=True)
    else:
        mutations(tmp, wasm)
        if NODE:
            host(tmp, wasm)
    print(f"Checked {len(rows)} framed payouts for {wasm.name}")


STAMP_SCANS = """  for i in xs { emit dst i; emit dst i; }
  for j in ys { emit dst j; }
"""

EXPAND = """stream stamp(mut array dst, array xs, array ys, word a, word b) returns word steps infer {
  emit dst a;
""" + STAMP_SCANS + """  emit dst b;
  return a;
}
stream join(mut array dst, array m, array zs, word c, word d) returns word steps infer {
  emit dst len(m); emit dst c;
  for i in m { emit dst i; }
  for j in zs { emit dst j; }
  emit dst d;
  return c;
}
plugin stamp upto 4 then join publish with quota(Calls);
"""


def check_expansion(tmp, expand):
    # The second stage has two independent limits, [14, 4] or [2, 4].
    # Charging both at the larger length used to inflate the deployment cap.
    tag, extent = ("expand", 14) if expand else ("shrink", 2)
    src, wasm = tmp / (tag + ".lor"), tmp / (tag + ".wasm")
    src.write_text(EXPAND if expand else EXPAND.replace(STAMP_SCANS, ""))
    # The guest layout still uses the uniform stride.
    meter, bill = compile_checked(src, wasm, 3, 2, 11, 4, max(extent, 4))
    cap = request_ops(src, wasm, [4, 4, 4])
    assert cap == bill["ops"]
    invoke("certify", src, wasm, "--ops", cap)
    expect("exceeds target limits", invoke("certify", src, wasm, "--ops", cap-1, reject=True))
    rows, replies = [], []
    for x, y, z in [([5]*4, [6]*4, [7]*4), ([], [], [8]*4), ([9], [10, 11], [12, 13, 14])]:
        n = max(len(x), len(y))
        bound = 3*n + 2 if expand else 2
        longest = max(bound, len(z))
        cells = len(x) + len(y) + len(z) + bound + 2*longest + 3
        price = ((8*n + 24 if expand else 22) + 6*longest, cells, bound)
        for a, b, c, d in [(10, 20, 30, MASK), (0, 20, 30, 40), (10, 20, 0, 40)]:
            middle = [a, *(v for v in x for _ in range(2)), *y, b] if expand else [a, b]
            payload = [len(middle), c, *middle, *z, d] if a and c else None
            for r, reads in compare(src, wasm, (), meter, bill, rows, replies, [x, y, z], [a, b, c, d],
                                    price, payload, full=bool(a and c)):
                streams = ([(0, x), (1, y)] if expand else []) + ([(3, middle), (2, z)] if a else [])
                assert reads == [(k, 4*j) for k, data in streams for j in range(len(data))]
                assert r.stores == len(middle) + (len(middle) + len(z) + 3 if a else 0)
    if NODE:
        assert engine(wasm, rows) == replies
    print(f"Checked three external readers, four word arguments and an intermediate of up to {extent} words")


PROBE = """stream compact(mut array dst, array xs) returns word steps infer {
  for x in xs { emit dst x; finish dst x; }
  return 1;
}
stream probe(mut array dst, array ys, word i) returns word steps infer {
  if index value = i in ys { emit dst value; }
  else { emit dst 4294967295; }
  return 1;
}
plugin compact upto 8 then probe publish with quota(Calls);
"""


def check_probe(tmp):
    # Reuse one unary instance. A lookup must see the retained length,
    # even after a larger successful pass and a write past that length.
    src, wasm = tmp / "probe.lor", tmp / "probe.wasm"
    src.write_text(PROBE)
    meter, bill = compile_checked(src, wasm, 1, 1, 6, 8, 8)
    rows, replies = [], []
    for xs, i in [([9, 8, 7], 1), ([9, 0, 0], 1), ([0]*3, 0), ([0, 4, 0], 0), ([], MASK)]:
        n = len(xs)
        kept = [x for x in xs if x]
        hit = i < len(kept)
        payload = [kept[i] if hit else MASK]
        price = (5*n + 16, 2*n + 1, n)
        for r, reads in compare(src, wasm, (), meter, bill, rows, replies, [xs], [i],
                                price, payload, full=False):
            assert reads == [(0, 4*j) for j in range(n)] + ([(1, 4*i)] if hit else [])
            assert r.stores == n + 1
    if NODE:
        assert engine(wasm, rows) == replies
    print("Checked unary rollback and lookup at the retained length")


def mutations(tmp, wasm):
    binary = wasm.read_bytes()
    gs = b"\x06\x07\x01\x7f\x00\x41\x80\x30\x0b"
    # Nonminimal encodings of the global count and offset are legal.
    assert binary.count(gs) == 1
    padded = tmp / "padded.wasm"
    padded.write_bytes(binary.replace(gs, b"\x06\x09\x81\x00\x7f\x00\x41\x80\xb0\x00\x0b"))
    invoke("certify", CLIENT, padded)
    if NODE:
        assert node(padded, "7,2,0,1", "--reader", "7,2", 636, 14, 1, 1, 2)["sent"] == [7, 2]
    # These images are still well-typed. Each violates either the layout
    # or the forwarding contract. Test the binary checker independently.
    for before, after, reason in [
            (gs, gs.replace(b"\x7f\x00", b"\x7f\x01"), "unsupported"),
            (gs, gs.replace(b"\x80\x30", b"\x80\x20"), "scratch offset"),
            (b"\x10\x02\x21\x07\x45", b"\x10\x02\x21\x08\x45", "forwarding"),
            (b"\x28\x02\x80\x20", b"\x28\x02\x80\x00", "other pass"),
            (b"\x36\x02\x80\x20", b"\x36\x02\x80\x30", "outside scratch"),
            (b"\x36\x02\x80\x30", b"\x36\x02\x80\x20", "outside scratch")]:
        assert before in binary
        bad = tmp / "wrong.wasm"
        bad.write_bytes(binary.replace(before, after))
        if shutil.which("wasm-validate"):
            subprocess.run(["wasm-validate", bad], check=True)
        invoke("certify", CLIENT, bad, reject=True)
        if WABT:
            reject(lambda: Module(bad.read_bytes()).run(
                [[7, 2, 0, 1], [7, 2]], [4, 636, 14, 1, 1, 2, 2]), reason)
        if NODE and before == gs:
            node(bad, "-", "--reader", "-", 40, 0, 1, 1, 0, reject=True)
    print("Checked padded headers and rejected six well-typed mutations")


def host(tmp, wasm):
    cap = request_ops(CLIENT, wasm, [4, 2])
    program = """
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {load, loadCertified, PublicationError} from './tools/plugin.mjs'
const [path, source, cap] = process.argv.slice(1)
const bytes = readFileSync(path)
const run = loadCertified(bytes, source, [4, 2], ['--request-ops', cap])
const args = [636, 14, 1, 2, 2]
const data = [[7, 2, 0, 1], [7, 2]]
const trap = Array(2)
Object.defineProperty(trap, 0, {get() { throw Error('unexpected read') }})
const raw = load(bytes)
const max = 0xffffffff
assert.equal(raw([trap, Array(max)], [max, max, 1, 1, 0]).status, 0)
bytes.fill(0)
assert.throws(() => run([trap, data[0]], args), /lengths differ/)
assert.equal(run([data[0], trap], [635, 14, 1, 2, 2]).status, 0)
assert.equal(run([[7, 2, 0, 0], data[1]], args).status, 1)
assert.throws(() => run(data, args, () => { throw Error('not acknowledged') }), e => {
  assert.ok(e instanceof PublicationError)
  assert.deepEqual(e.receipt, {status: null, sent: [7,2], spent: 1, remaining: 1})
  assert.match(e.cause.message, /not acknowledged/)
  return true
})
assert.deepEqual(run(data, args), {status: 4, sent: [7,2], spent: 1, remaining: 1})
"""
    subprocess.run([NODE, "--input-type=module", "-e", program, wasm, CLIENT, str(cap)],
                   cwd=ROOT, env=dict(os.environ, LORENZ=str(CLI)), check=True, timeout=10)
    wire, policy, output = (tmp / name for name in ("wire", "policy", "output"))
    wire.write_bytes(bytes([7, 2, 0, 1]))
    policy.write_bytes(bytes([7, 2]))
    args = ["--bytes", wire, "--reader-bytes", policy, 636, 14, 1, 1, 2,
            "--write", output, "--certify", CLIENT, "--request-ops"]
    expect("--request-ops allows", node(wasm, *args, cap-1, reject=True))
    assert not output.exists()
    assert node(wasm, *args, cap)["status"] == 4 and output.read_bytes() == policy.read_bytes()
    print("Checked admission before input reads, certified lengths and one publication debit")


def paired_search(tmp):
    """Neither pair of matching strategies meets both caps."""
    src = tmp / "two-choices.lor"
    src.write_text("""
stream branchy(mut array dst, array input) returns word steps infer {
  for x in input { if x == 0 { emit dst x + 7; } else { emit dst x + 11; } }
  return 1;
}
stream average(mut array dst, array input) returns word steps infer {
  for x in input { if x == 0 { emit dst x * 3 + 7; } else { emit dst x * 5 + 11; } }
  return 1;
}
plugin branchy upto 100 then average publish with quota(Calls);
""")
    shape = ("--lengths", "3")
    def pick(name, objective, *caps):
        opts = ("--min", objective, *caps)
        path = tmp / f"{name}.wasm"
        text = invoke("compile", src, path, *shape, *opts)
        assert text == invoke("certify", src, path, *shape, *caps)
        assert text == invoke("target", src, *shape, *opts)
        return path, report(text), request_ops(src, path, [3])
    small, s, slow = pick("small", "bytes")
    fast, f, few = pick("fast", "ops")
    mid, m, cap = pick("mixed", "bytes", "--request-ops", 257)
    assert (few, cap, slow) == (248, 257, 272)
    assert (s["bytes"], m["bytes"], f["bytes"]) == (416, 436, 455)
    assert f["ops"] < m["ops"] < s["ops"]
    reject_cap = ("--bytes", m["bytes"], "--request-ops", cap-1)
    expect(str(cap), invoke("target", src, *shape, *reject_cap, reject=True))
    invoke("certify", src, small, *shape, "--request-ops", cap, reject=True)
    invoke("certify", src, fast, *shape, "--bytes", m["bytes"], reject=True)
    if NODE:
        for path in (small, mid, fast):
            assert node(path, "0,1,2", 1000, 9, 1, 1)["sent"] == [46, 71, 76]
    print("Checked independent stage selection at the request limit")


def paired_swaps(tmp):
    both = tmp / "both.wasm"
    rev = tmp / "reverse.wasm"
    forward = (*SWAP, *PAYOUT_SWAP)
    backward = (*PAYOUT_SWAP, *SWAP)
    text = invoke("compile", CLIENT, both, *forward)
    assert invoke("compile", CLIENT, rev, *backward) == text
    assert both.read_bytes() == rev.read_bytes()
    assert invoke("certify", CLIENT, both, *forward) == text
    for opts in ((), SWAP, PAYOUT_SWAP):
        invoke("certify", CLIENT, both, *opts, reject=True)
    invoke("check", CLIENT, *SWAP, *SWAP, reject=True)
    invoke("check", CLIENT, *SWAP, "--replace", PAYOUT_SWAP[1], reject=True)
    expect("status=4 sent=[7,13,8,5] spent=1", invoke(
        "trace", CLIENT, "--wasm", both, "7,10,8,5,7,3,0,1", "--reader",
        "7,20,8,5", 2064, 28, 1, 1, 18, *forward))
    print("Checked both swaps in both orders and rejection of a missing or repeated swap")


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        tmp = Path(folder)
        if WABT and shutil.which("wat2wasm"):
            fixture(tmp)
        paired_search(tmp)
        paired_swaps(tmp)
        check_probe(tmp)
        check_expansion(tmp, True)
        check_expansion(tmp, False)
        for extra in ((), SWAP, PAYOUT_SWAP):
            check_payout(tmp, extra)
