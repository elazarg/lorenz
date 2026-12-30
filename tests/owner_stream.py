"""Check allocating streams and retry receipts, including retained input owners."""
import argparse
from pathlib import Path
from shutil import copyfile
from tempfile import TemporaryDirectory

import source
from owner_compile import DRIVER, quote
from owner_transform import driver
from plugin_meter import MASK, Module
from plugin_repeat import leb128
from plugins import NODE, ROOT, WABT, engine, invoke, report, wire

FRAME = ROOT / "examples/owners/frame.lorlib"
VARIANTS = """use "varint.lorlib";
export crossings, starts, pack, maybe, flipped;
stream crossings(mut array dst, array src, word threshold) steps infer {
  let high = 0;
  for sample in src {
    if sample >= threshold {
      if high == 0 { emit dst sample; }
      set high = 1;
    } else { set high = 0; }
  }
}

proc move(array xs) {}

proc starts(array xs, word threshold) returns ((array | array) xs) {
  array dst;
  call crossings(dst, xs, threshold) upto 4 {
    drop xs;
    call move(dst) as (xs);
    left xs array;
  } else {
    drop dst;
    right xs array;
  }
}

proc maybe(array xs) {
  array dst;
  call varint(dst, xs) upto 16 {
    drop xs;
    call move(dst) as (xs);
  } else {
    drop dst;
  }
}

proc flipped(array xs) returns ((array | array) xs) {
  array dst;
  call varint(dst, xs) upto 16 {
    drop xs;
    call move(dst) as (xs);
    right xs array;
  } else {
    drop dst;
    left xs array;
  }
}

proc pack(array xs) returns ((array | array) xs) {
  array dst;
  call varint(dst, xs) upto 16 {
    drop xs;
    call move(dst) as (xs);
    left xs array;
  } else {
    drop dst;
    right xs array;
  }
}
"""


def plan(name, xs, words):
    """Output and steps for planning once, including the caller's fixed work."""
    if name == "frame":
        return wire(xs), 13 + 8*len(xs) + 2*xs.count(0)
    if name == "starts":
        threshold, = words
        high = [x >= threshold for x in xs]
        data = [x for i, x in enumerate(xs) if high[i] and (not i or not high[i-1])]
        return data, 8 + 7*len(xs) + sum(high) + 2*len(data)
    assert name == "pack"
    data = leb128(xs)
    # A five-byte encoding consumes the entire repeat without an early break.
    extra = len(data) - len(xs)
    full = sum(x >= 1 << 28 for x in xs)
    return data, 5 + 12*len(xs) + 15*extra - 6*full


def result(name, xs, data, once, limit, cells):
    """Logical peaks and refunds, including the cost of staging the original owner."""
    n, m = len(xs), len(data)
    retry = name == "frame"
    base = n + 2 + int(retry)  # source, fresh destination and optional count
    if cells < base:
        return None
    steps = n + 3
    if m > limit:
        # Neither planning pass can ask for an allocation beyond the cap.
        steps += (2 if retry else 1)*once
        return [*xs, 2, n, steps, 0, base, base-n-1, 2, 2]
    if cells < n + 2 + m:
        steps += (2*once + 3 if retry else once + 1) + m
        return [*xs, 2, n, steps, m-1, base, base-n-1, 2, 2]
    steps += 2*once + m + (3 if retry else -1)
    peak = base + m
    if cells < peak:
        # Freeing the count suffices only after paying for one more pass.
        assert retry and cells == peak-1
        steps += once - 2
        peak -= 1
    return [*data, 1, m, steps, 0, peak, peak-m-1, 2, 2]


def inputs(name):
    if name == "frame":
        for xs in ([42, 0, 7], [], [0, 0, 0], [0]*4, [MASK]*6, [1]*7):
            yield xs, []
    elif name == "starts":
        for threshold in (5, 0, MASK):
            yield [2, 6, 7, 3, 8, 9, 4, 4], [threshold]
        yield [], [1]
        yield [5], [5]  # A fresh owner can equal the original element for element.
        yield [MASK, 0, MASK], [MASK]
        yield [1, 0]*4, [1]
        yield [1, 0]*4 + [1], [1]
    else:
        for xs in ([0, 127, 128], [], [MASK]*3 + [0], [MASK]*3 + [128]):
            yield xs, []
        for shift in (14, 21, 28):
            yield [(1 << shift)-1, 1 << shift, MASK], []


def default_frame(tmp):
    """Keep the compiled reader limit, but leave both stream calls at their default."""
    copyfile(ROOT / "lib/framing.lorlib", tmp / "framing.lorlib")
    path = tmp / "frame-default.lorlib"
    text = FRAME.read_text().replace("../../lib/framing.lorlib", "framing.lorlib")
    assert text.count(" upto 4096") == 2
    path.write_text(text.replace(" upto 4096", ""))
    # A refusal returns the unchanged input. Only one attempt can retain
    # space, and only that attempt can run a second pass.
    fast = tmp / "fast.lorlib"
    copyfile(FRAME.with_name("framing-fast.lorlib"), fast)
    other = tmp / "frame-fast.lorlib"
    other.write_text(path.read_text().replace("framing.lorlib", fast.name))
    invoke("check", other, "--against", path)
    for n in (0, 1, 2, 3, 4, 4096, MASK):
        w = min(MASK, 2*n+2)
        for client, rate, base in ((path, 30, 40), (other, 18, 34)):
            price = invoke("price", client, "frame", n).splitlines()[0]
            assert f"steps<={n+rate*(n+w)+base+3*w} cells<={2*n+2+3*w} frames<=2" in price
    return path


def samples(name, limit):
    if name == "frame" and limit == MASK:
        # These same inputs exceed the explicit 4,096-word cap below.
        for n in (2048, 4096):
            xs = [0]*n
            data, once = plan(name, xs, [])
            for cells in (3*n+4, 3*n+5):  # retry after dropping count, then direct
                packet = result(name, xs, data, once, limit, cells)
                assert packet[-8:-6] == [1, 2*n+2] and packet[-4] == cells
                yield xs, [packet[-6], cells, 2], packet
                yield xs, [packet[-6]-1, cells, 2], None
        return
    for xs, words in inputs(name):
        data, once = plan(name, xs, words)
        n, cut = len(xs), len(xs) + 2 + len(data)
        for cells in sorted({n, n+1, n+2, n+3, cut-1, cut, cut+1, MASK}):
            packet = result(name, xs, data, once, limit, cells)
            if packet is None:
                yield xs, [MASK, cells, 2, *words], None
                continue
            cost = packet[-6]
            yield xs, [cost, cells, 2, *words], packet
            yield xs, [cost-1, cells, 2, *words], None
            yield xs, [cost, cells, 1, *words], None
            if name == "frame" and xs == [42, 0, 7] and cells in (10, 11, 12):
                assert (packet[-8], cost) == {10: (2, 93), 11: (1, 130), 12: (1, 93)}[cells]
                if cells == 11:
                    yield xs, [93, cells, 2], None
    if name == "frame" and limit == 4096:
        # Exactly 4,096 output words, then an over-cap result and a full reader.
        for n in (2047, 2048, 4096):
            xs = [0]*n
            packet = result(name, xs, *plan(name, xs, []), limit, MASK)
            yield xs, [packet[-6], MASK, 2], packet


def publication(xs, packet):
    """Encode a checked logical result on the rewrite-v2 wire."""
    # Only the right arm of these procedures keeps the original allocation.
    # A fresh left still carries its own payload, even if equal or empty.
    if packet[-8] == 2:
        assert packet[:-8] == xs and packet[-7] == len(xs)
        return [6, *packet[-7:]]
    assert packet[-8] == 1
    return packet


def replay(wasm, meter, quotes, cases, upto, original=None, *, reach_ops=None):
    rows, replies, tried = [], [], set()
    full_costs = []

    def offer(xs, args, outer, packet, ack=True, short=None):
        calls = outer[3]
        status = 0 if short else 1 if packet is None else 2 if not calls else 4 if ack else 3
        sent = publication(xs, packet) if status >= 3 else None
        spent = int(sent is not None)
        rows.append((xs, outer + args, ack))
        replies.append(dict(status=status, sent=sent, spent=spent, remaining=calls-spent))
        n = len(xs)
        if meter and (n <= 32 or short == "length" or reach_ops is not None):
            guest = quotes[min(n, upto)]["guest"]
            reads, writes = [], []
            got = meter.run(xs, [n, *outer, *args], ack, limit=guest["ops"],
                            reads=reads, writes=writes)
            assert (got.status, got.sent) == (status, sent), (wasm.name, rows[-1], got, sent)
            assert got.stack <= guest["stack"] and got.control <= guest["control"]
            if short:
                assert not reads and not writes
                if short != "length":
                    assert got.ops <= guest["denialOps"][short]
            elif reach_ops is not None:
                # Even a retry scans the initialized prefix once. No store
                # can borrow unused input space when the reader is half full.
                assert reads == [(0, 4*i) for i in range(n)]
                assert all(addr >= 4*upto for addr in writes)
                if n == upto and status == 4:
                    full_costs.append(got.ops)
            if spent:
                # Retaining the input must not require a second scan to copy it.
                # Scratch may still contain speculative words after the footer.
                if packet[-8] == 2:
                    assert reads == [(0, 4*i) for i in range(n)]
                else:
                    assert set(reads) == {(0, 4*i) for i in range(n)}
                assert set(writes) >= {meter.scratch + 4*i for i in range(len(sent))}

    axes = ("steps", "cells", "frames", "calls")
    for xs, args, packet in cases:
        outer = [quotes[len(xs)]["source"][key] for key in axes]
        offer(xs, args, outer, packet)
        if original is not None:
            inherited = [original[len(xs)]["source"][axis] for axis in axes]
            assert all(a <= b for a, b in zip(outer, inherited, strict=True))
            offer(xs, args, inherited, packet)
        key = None if packet is None else (packet[-8], len(packet) == 8)
        if key not in tried:
            tried.add(key)
            for i, axis in enumerate(axes[:3]):
                short = outer.copy()
                short[i] -= 1
                offer(xs, args, short, packet, short=axis)
            offer(xs, args, [*outer[:3], 0], packet)
            offer(xs, args, [*outer[:3], 2], packet, ack=False)
    offer([0]*(upto+1), args, [MASK]*4, None, short="length")
    if meter and reach_ops is not None:
        assert reach_ops in full_costs, (reach_ops, full_costs)
    if NODE:
        for row, actual, expected in zip(rows, engine(wasm, rows), replies, strict=True):
            assert actual == expected, (wasm.name, row, actual, expected)
    return len(rows)


def same_words(tmp, path):
    """Five encodes as itself. Only the origin tells us which tag bit to use."""
    groups = {}
    for name, old, new in [("maybe", 0, 0), ("flipped", 1, 2)]:
        wasm = tmp / f"{name}.wasm"
        options = ("--owner", name, "--upto", 16, "--pages", 1)
        invoke("compile", path, wasm, *options)
        q = quote(path, wasm, options, 1)
        assert q["ownerABI"] == "rewrite-v2"
        outer = [q["source"][k] for k in ("steps", "cells", "frames", "calls")]
        rows, expected = [], []
        groups[name] = []
        meter = Module(wasm.read_bytes()) if WABT else None
        for steps, cells, tag, retain in [(23, 3, old, True), (38, 4, new, False)]:
            args = [steps, cells, 2]
            footer = [1, steps, 0, cells, cells-2, 2, 2]
            groups[name].append(([5], args, [5, tag, *footer]))
            sent = [4+tag, *footer] if retain else [5, tag, *footer]
            rows.append(([5], outer + args, True))
            expected.append(dict(status=4, sent=sent, spent=1, remaining=0))
            if meter:
                got = meter.run([5], [1, *outer, *args], True, limit=q["guest"]["ops"])
                assert (got.status, got.sent) == (4, sent)
        if NODE:
            assert engine(wasm, rows) == expected
    driver(path, groups)
    return sum(map(len, groups.values()))


def check(tmp):
    variant = tmp / "streams.lorlib"
    copyfile(ROOT / "lib/varint.lorlib", tmp / "varint.lorlib")
    variant.write_text(VARIANTS)
    # The stream's allocation cap and the compiled reader limit are separate.
    # Varint can write five tentative words per input before a refusal.
    clients = [(FRAME, [("frame", 4096, 4096)]),
               (default_frame(tmp), [("frame", MASK, 4096)]),
               (DRIVER / "cases.lorlib", [("frame", 8, 8)]),
               (variant, [("starts", 4, 4096), ("pack", 16, 2048)])]
    count = same_words(tmp, variant)
    for path, specs in clients:
        groups = {name: list(samples(name, limit)) for name, limit, _ in specs}
        driver(path, groups)
        for name, limit, upto in specs:
            cases = groups[name]
            wasm = tmp / f"{name}-{limit}-{upto}.wasm"
            options = ("--owner", name, "--upto", upto, "--pages", 1)
            text = invoke("compile", path, wasm, *options)
            assert text == invoke("certify", path, wasm, *options)
            bill = report(text)
            assert bill["pages"] == 1
            meter = Module(wasm.read_bytes()) if WABT else None
            lengths = sorted({len(xs) for xs, _, _ in cases} | {upto})
            quotes = {n: quote(path, wasm, options, n) for n in lengths}
            for q in quotes.values():
                assert q["ownerABI"] == "rewrite-v2" and q["wordCount"] == 3 + int(name == "starts")
                assert q["guest"]["ops"] <= bill["ops"]
            count += replay(wasm, meter, quotes, cases, upto,
                            reach_ops=bill["ops"] if limit == MASK else None)
    print(f"Checked {count} owner stream requests (Node={bool(NODE)}, WABT meter={bool(WABT)})")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lorenz", type=Path, default=ROOT / ".lake/build/bin/lorenz")
    source.CLI = parser.parse_args().lorenz.resolve()
    with TemporaryDirectory() as folder:
        check(Path(folder))
