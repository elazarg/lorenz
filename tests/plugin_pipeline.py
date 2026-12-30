"""Verify three private stages, alternating buffers and a single offered frame."""
import argparse
from itertools import product
from pathlib import Path
from shutil import copyfile
from tempfile import TemporaryDirectory

import source
from plugin_chain import compare
from plugin_meter import MASK, Module
from plugin_readers import ORIGINAL, REPLACEMENT, batches, payout, request_ops
from plugin_update import histogram
from plugins import BASE, EX, FAST, NODE, ROOT, WABT, engine, expect, invoke, report, wire

PAYOUT = EX / "return-payout.lor"
HIST = EX / "framed-histogram.lor"
FRAME = ROOT / "lib/framing.lorlib"

# Read the length instead of maintaining a running count. Zero is still a
# valid result. The client must accept a complete frame even on empty input.
FAST_FRAME = """export stuffFrame;
stream stuffFrame(mut array out, array src) returns word steps infer {
  for item in src {
    if item == 0 { emit out item; }
    emit out item;
  }
  emit out 0;
  emit out 1;
  return len(src);
}
"""


def build(client, wasm, extra=()):
    opts = (*extra, "--pages", 1)
    text = invoke("compile", client, wasm, *opts)
    assert text == invoke("certify", client, wasm, *opts)
    bill = report(text)
    assert bill["pages"] == 1 and bill["bytes"] == wasm.stat().st_size
    # Stages one and three share the wider of their two destinations.
    count, limit = (1, 4095) if client == HIST else (2, 512)
    low = 4 * count * limit
    high = low + 4*(2*limit + 2)
    expect(f"scratch_offset={low} intermediate_offset={low},{high} guest_frames=2", text)
    meter = Module(wasm.read_bytes()) if WABT else None
    if meter:
        assert (meter.cuts, meter.input_limit) == ((1, count, count), limit)
        assert (meter.pages, meter.locals) == (1, bill["locals"])
        assert meter.scratch == low and meter.buffers[0] == (low, high)
    return meter, bill


def payments(tmp, client, tag, extra, savings):
    wasm = tmp / (tag + ".wasm")
    meter, bill = build(client, wasm, extra)
    rows, replies = [], []

    def check(raw, batch, policy, total, full=False, trace=False):
        n, p = len(raw), len(policy)
        steps = 21*n*n + 10*n*p + 55*n + 53 - savings(n, p)
        price = (steps, 4*n + p + 2, f"{n},{n}")
        result = payout(batch, policy, total) if batch is not None else None
        payload = wire(result) if result is not None else None
        for r, reads in compare(client, wasm, extra, meter, bill, rows, replies, [raw, policy],
                                [total], price, payload, full=full, trace=trace):
            assert reads[:n] == [(0, 4*i) for i in range(n)]
            if batch is None:
                assert len(reads) == n  # No policy lookup after a malformed frame.
            last = [i for reader, i in reads if reader == 3]
            if payload is None:
                assert not last
            else:
                assert last == [4*i for i in range(len(result))]
                assert r.stores == len(batch) + len(result) + len(payload)

    sample = [0, 3, 4, 7, 0, 2]
    cap = [0, 5, 4, 7]
    check(wire(sample), sample, cap, 12, True, True)
    assert replies[0]["sent"] == [0, 0, 5, 4, 7, 0, 1]
    trace = not extra or not (NODE or meter)
    check(wire(sample), sample, [0, 4, 4, 7], 12, full=True, trace=trace)
    check(wire(sample) + [0], None, cap, 12, full=True, trace=trace)
    check(wire([]), [], [], 0, full=True, trace=trace)
    if meter or NODE:
        for batch, policy, total in batches():
            check(wire(batch), batch, policy, total)
    if NODE:
        assert engine(wasm, rows) == replies
    return len(rows)


def replacements(tmp):
    alternate = tmp / "quick.lorlib"
    alternate.write_text(FAST_FRAME)
    choices = [(BASE, FAST), (ORIGINAL, REPLACEMENT), (FRAME, alternate)]
    for old, new in choices:
        expect("identical admission gates", invoke("relink", PAYOUT, old, new))
    expect("identical admission gates and offers", invoke("relink", PAYOUT, BASE, FAST, "--same"))

    def swaps(changes):
        return tuple(x for old, new in changes for x in ("--replace", old, new))

    # Fixed prices keep the caller's admission threshold for every subset.
    count = 0
    for mask in range(8):
        extra = swaps(pair for j, pair in enumerate(choices) if mask & (1 << j))
        count += payments(tmp, PAYOUT, f"pinned{mask}", extra, lambda n, p: 0)
    invoke("certify", PAYOUT, tmp / "pinned7.wasm", *swaps(reversed(choices)))
    invoke("certify", PAYOUT, tmp / "pinned7.wasm", reject=True)

    # Remove only the client's prices. The cheaper providers now admit
    # requests previously denied. Each reduction applies at the wire bound.
    inferred = tmp / "inferred.lor"
    for old, _ in choices:
        copyfile(old, tmp / old.name)
    inferred.write_text('''use "decode-frame.lorlib";
use "summarize.lorlib";
use "framing.lorlib";
plugin decodeFrame upto 512 then payout then stuffFrame accept 1 publish with quota(Calls);
''')
    extra = swaps((tmp / old.name, new) for old, new in choices)
    count += payments(tmp, inferred, "inferred", extra, lambda n, p: n + (2*n*p + 4) + (4*n + 2))
    # At lengths (4,2), the inferred threshold drops from 689 to 647.
    args = ("7,2,0,1", "--reader", "7,2", 647, 20, 1, 1, 2)
    expect("status=0 sent=none spent=0", invoke("trace", inferred, *args))
    expect("status=4 sent=[7,2,0,1] spent=1", invoke("trace", inferred, *args, *extra))
    expect("cannot prove identical admission", invoke("check", inferred, *extra, "--same", reject=True))
    print(f"Checked {count} payout requests with fixed and inferred prices")


def counts(tmp):
    wasm = tmp / "bins.wasm"
    meter, bill = build(HIST, wasm)
    assert request_ops(HIST, wasm, [4095]) == bill["ops"]
    for n in (0, 1, 64, 4002, 4095):
        assert request_ops(HIST, wasm, [n]) <= 131*n + 147
    rows, replies = [], []

    def check(raw, keys, full=False, trace=False, large=False):
        n = len(raw)
        price = (31*n + 32, 4*n + 2, f"{n},{n}")
        payload = wire(histogram(keys)) if keys is not None else None
        for r, reads in compare(HIST, wasm, (), None if large else meter, bill, rows, replies,
                                [raw], [], price, payload, full=full, trace=trace, pending=True):
            want = [(0, 4*i) for i in range(n)]
            if keys is not None:
                k = len(keys)
                high = meter.buffers[1][0]
                want.extend((1, 4*i) for i in range(k))  # Allocate k bins.
                for i, x in enumerate(keys):
                    want.append((1, 4*i))
                    if x < k:
                        want.append((-1, high + 4*x))
                want.extend((2, 4*i) for i in range(k))  # Frame only completed bins.
                assert r.stores == 2*k + sum(x < k for x in keys) + len(payload)
            assert reads == want

    for keys in ([2, 0, 2, 9], [1, 1], [], [0], [MASK, 1, 0, 0]):
        check(wire(keys), keys, True, True)
    assert replies[0]["sent"] == [1, 0, 0, 2, 0, 0, 0, 1]
    for bad in ([], [1, 0], [0, 2, 0, 1], [0, 1, 1]):
        check(bad, None, True, True)
    if meter or NODE:
        for n in range(4):
            for keys in product((0, 1, 2, MASK), repeat=n):
                check(wire(keys), keys)
    if NODE:
        # The decoder and encoder never coexist. The exact grant (16,010),
        # one short, and a host with 16,384 cells all use the same one-page file.
        raw = wire([0]*2000)
        check(raw, [0]*2000, full=True, trace=True, large=True)
        rows.append((raw, [124094, 16384, 1, 1], True))
        replies.append(dict(status=4, sent=wire([2000] + [0]*1999), spent=1, remaining=0))
        check([0]*4002, None, large=True)  # Same length, missing the terminator.
        check(wire([MASK]*4093), [MASK]*4093, large=True)
        check(wire([]), [])
        rows.append(([1]*4096, [MASK, MASK, 1, 1], True))
        replies.append(dict(status=0, sent=None, spent=0, remaining=1))
        assert engine(wasm, rows) == replies
    print(f"Checked {len(rows)} framed histograms including pending updates")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lorenz", type=Path, default=ROOT / ".lake/build/bin/lorenz")
    source.CLI = parser.parse_args().lorenz.resolve()
    with TemporaryDirectory() as folder:
        replacements(Path(folder))
        counts(Path(folder))
