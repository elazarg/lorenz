"""Replay certified single- and multi-reader plugins. Run from the Lorenz root."""
import argparse
from base64 import b64decode
from bisect import bisect_right
from dataclasses import dataclass, replace
from itertools import islice, product
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory
from typing import NamedTuple

sys.path.insert(0, str(Path("tests").resolve()))
import owner_compile as owner
import owner_extend as extend
import owner_stream as stream
from owner_transform import model as rewrite_model
from plugin_cascade import CASCADE, readings, sensor
from plugin_frequencies import BINS, SCAN, answers, price as frequency_price
from plugin_meter import MASK, Module, Result
import plugin_lookup as lookup
import plugin_pipeline as pipeline
from plugin_ports import decision
import plugin_readers as multi
from plugin_records import CSV, paths as filter_paths
from plugin_repeat import REPEAT, VARINT, leb128
from plugin_routes import INDEPENDENT
import plugin_traversal as traversal
import plugin_update as update
from plugin_width import unpack
from plugins import ENTRY, NODE, SWAP, engine, expect, invoke, report, wire
import source as driver
from wabt import Observation, instrument, replay

PROBE = Path(__file__).with_name("Probe.lean")
CHAIN = multi.EX / "framed-payout.lor"
DELTA = multi.EX / "delta-roundtrip.lor"
TOPK = multi.EX / "topk.lor"
TOPK_COUNT = multi.EX / "topk-count.lor"
WINDOW = multi.EX / "window.lor"
GATHER_FRAME = multi.EX / "gather-frame.lor"
INTERLEAVE = multi.EX / "interleave.lor"
PAIRS = multi.EX / "interleave-lengths.lor"
MERGE = multi.EX / "merge.lor"
RANGES = multi.EX / "ranges.lor"
COMPACT = multi.EX / "ranges-compact.lor"
TELEMETRY = multi.EX / "telemetry.lor"
ALARMS = multi.EX / "alarms.lor"
FALLBACK = multi.EX / "alarm-fallback.lor"
ALLOWANCE = multi.EX / "allowance.lor"
LIMIT = 4096
CAPS = ("--ops", 151599, "--pages", 1, "--allow", "Calls=1")


@dataclass
class Case:
    name: str
    readers: list[list[int]]
    args: list[int]  # steps, cells, frames, calls, then any word parameters
    status: int
    sent: list[int] | None = None
    scratch: list[int] | None = None
    reads: list[int] | None = None
    stores: int | None = None
    tees: list[tuple[int, int]] | None = None
    intermediate: list[int] | None = None
    handoff: list[int] | None = None
    reaches_cap: bool = False
    writes: list[tuple[int, int]] | None = None
    helper_words: list[list[int]] | None = None
    route: dict[str, bool] | None = None  # replies in source order
    table: dict[int, int] | None = None  # read-only lookup snapshot
    queries: tuple[tuple[int, int | None], ...] = ()
    work: int | None = None  # source steps through validation, before publication

    @property
    def params(self):
        first, *more = map(len, self.readers)
        return [first, *self.args[:4], *more, *self.args[4:]]

    @property
    def ack(self):
        return list(self.route.values()) if self.route else self.status != 3

    @property
    def attempts(self):
        if self.sent is None:
            return []
        if not self.route:
            return [("publish", self.ack)]
        credits = self.args[3] - len(self.queries)
        return decision(self.sent, self.route, self.ack, credits, self.status != 0)[1]

    def services(self, meter):
        ports = self.route or {"publish": self.ack}
        assert bool(meter.lookup) == (self.table is not None)
        return {**ports, meter.lookup["name"]: self.table} if meter.lookup else ports


def stage(samples, count):
    # Like the Node host, retain stale suffixes after short requests.
    # On denial, require the guest to return without any staged words.
    empty = [[] for _ in range(count)]
    memory = empty
    for sample in samples:
        if sample.status:
            memory = [xs + old[len(xs):] for xs, old in zip(sample.readers, memory, strict=True)]
        yield sample, memory if sample.status else empty


def host_input(readers):
    return readers[0] if len(readers) == 1 else readers


def frames():
    # Construct inputs after both builds. Scratch may have a valid prefix
    # even if the last word invalidates the frame or no credit is available.
    def case(name, xs, status, scratch=(), budget=None):
        n = len(xs)
        args = budget or [8*n + 11, 2*n, 1, 1]
        return Case(name, [xs], args, status, list(scratch) if status >= 3 else None,
                    list(scratch), list(range(0, 4*n, 4)) if status else [])

    payload = [42, 0, 7]
    xs = wire(payload)
    yield case("exact", xs, 4, payload)
    yield case("replacement-only price", xs, 0, budget=[53, 12, 1, 1])
    yield case("short steps", xs, 0, budget=[58, 12, 1, 1])
    yield case("short cells", xs, 0, budget=[59, 11, 1, 1])
    yield case("short frames", xs, 0, budget=[59, 12, 0, 1])
    yield case("no calls", xs, 2, payload, [59, 12, 1, 0])
    yield case("refused", xs, 3, payload, [59, 12, 1, 2])
    wide = [MASK, 0, 0x80000000, 0, 17]
    yield case("unsigned", wire(wide), 4, wide, [MASK]*4)
    yield case("empty publication", [0, 1], 4)
    yield case("empty refusal", [0, 1], 3)
    yield case("empty input", [], 1)
    yield case("lone escape", [8, 0], 1, [8])
    yield case("trailing word", [7, 0, 1, 2], 1, [7])
    yield case("bad escape", [0, 2], 1, budget=[27, 4, 1, 0])
    yield case("at capacity", [9, 0, 3] + [7]*(LIMIT-3), 1, [9])
    yield case("over capacity", [7]*(LIMIT-1) + [0, 1], 0)


def first_batch_reads(replacement, base=0):
    # 501, 733, then 501 again. On the repeated ID the replacement
    # visits only the first batch word and skips the policy scan.
    b = list(range(base, base + 24, 4))
    p = list(range(2048, 2064, 4))
    last = b[:1] if replacement else b + p[:2]
    return [b[0], *b, *p[:2], b[1], b[2], *b, *p, b[3], b[4], *last, b[5]]


def payouts(source, replacement):
    for i, (batch, policy, total) in enumerate(islice(multi.batches(), 16)):
        inputs = [batch, policy]
        work, room = multi.payout_price(source, len(batch), len(policy))
        payload = multi.payout(batch, policy, total)
        reads = first_batch_reads(replacement) if i == 0 else None
        yield Case(f"batch {i}", inputs, [work, room, 1, 1, total],
                   1 if payload is None else 4, payload, payload, reads)
        if i in (0, 2):  # First the batch is longer, then the policy is longer.
            yield Case("short steps", inputs, [work-1, room, 1, 1, total], 0)
            yield Case("short cells", inputs, [work, room-1, 1, 1, total], 0)
            yield Case("short frames", inputs, [work, room, 0, 1, total], 0)
            yield Case("no calls", inputs, [work, room, 1, 0, total], 2, scratch=payload)
            yield Case("refused", inputs, [work, room, 1, 2, total], 3, payload, payload)
        if i == 2:
            # At lengths (2,4) distinguish each admission gate independently.
            for w, c in [(269, 10), (675, 8)]:
                status = 4 if source == multi.LENGTHS else 0
                yield Case(f"cross-price {w}/{c}", inputs, [w, c, 1, 1, total],
                           status, payload if status else None)
    for i in range(2):
        inputs = [[], []]
        inputs[i] = [7] * 513
        yield Case(f"reader {i} over capacity", inputs, [MASK, MASK, 1, 1, 0], 0)


def chains(replacement):
    # The public budget substitutes the wire length for the decoder's
    # worst-case output. The consumer receives the actual retained length.
    for i, (batch, policy, total) in enumerate(islice(multi.batches(), 16)):
        inputs = [wire(batch), policy]
        n, p = map(len, inputs)
        work, room = 21*n*n + 10*n*p + 45*n + 40, 3*n+p
        payload = multi.payout(batch, policy, total)
        reads = list(range(0, 4*n, 4)) + first_batch_reads(replacement, 4096) if i == 0 else None
        args = [work, room, 1, 1, total]
        pair = [1, len(batch)]
        yield Case(f"framed batch {i}", inputs, args, 1 if payload is None else 4,
                   payload, payload, reads, intermediate=batch, handoff=pair)
        if i == 0:
            for k, name in enumerate(("short steps", "short cells", "short frames")):
                short = args.copy()
                short[k] -= 1
                yield Case(name, inputs, short, 0)
            for name, calls, status in [("no calls", 0, 2), ("refused", 2, 3)]:
                yield Case(name, inputs, [work, room, 1, calls, total], status,
                           payload if calls else None, payload, reads, intermediate=batch, handoff=pair)
    for name, xs, words in [
            ("empty input", [], []), ("truncated", [8, 0], [8]),
            ("trailing word", [7, 2, 0, 1, 8], [7, 2]),
            ("at capacity", [9, 0, 3] + [7]*509, [9])]:
        yield Case(name, [xs, [7, 2]], [MASK, MASK, 1, 1, 2], 1, scratch=[],
                   reads=list(range(0, 4*len(xs), 4)), intermediate=words, handoff=[0, len(words)])
    for i, inputs in enumerate([[[7]*513, []], [[0, 1], [8]*513]]):
        yield Case(f"reader {i} over capacity", inputs, [MASK, MASK, 1, 1, 0], 0)


def shortfall(row, i):
    args = row.args.copy()
    args[i] -= 1
    gate = ("steps", "cells", "frames")[i]
    return Case(f"{row.name} short {gate}", row.readers, args, 0)


def boundaries(row):
    """Vary one gate or the publication decision on a successful request."""
    for i in range(3):
        yield shortfall(row, i)
    yield replace(row, name="no calls", args=[*row.args[:3], 0, *row.args[4:]],
                  status=2, sent=None, reaches_cap=False)
    yield replace(row, name="refused", args=[*row.args[:3], 2, *row.args[4:]], status=3)


def walks(source):
    # The tie followed by decreasing tails makes the choice of side
    # observable in the output, even when the heads have equal values.
    pairs = [
        ("mixed", [1, 4], [2, 4, 7]),
        ("tie", [2, 1], [2, 0]),
        ("unsigned", [1 << 31, MASK], [1, MASK]),
        ("left tail", [4, 8, 9, MASK], [0]),
        ("right tail", [0], [4, 8, 9, MASK]),
        ("empty left", [], [MASK, 0]),
        ("empty right", [0, MASK], []),
        ("both empty", [], []),
    ]
    if source in (INTERLEAVE, PAIRS):
        pairs.append(("one pair", [7]*LIMIT, [8]))
    for name, a, b in pairs:
        (steps, cells, _), visits, out = traversal.oracle(source.stem, a, b)
        reads = [4*LIMIT*r + off for r, off in visits]
        row = Case(name, [a, b], [steps, cells, 1, 1], 4, out, out, reads, stores=len(out))
        yield row
        if name == "mixed":
            yield from boundaries(row)
            if source in (INTERLEAVE, PAIRS):
                expect(f"steps<={steps} cells<={cells} frames<=1", invoke("price", source, len(a), len(b)))
                # For lengths (2,3), independently distinguish the two admission gates.
                for work, room in ((19, 11), (25, 9)):
                    args = [work, room, 1, 1]
                    label = f"cross-price {work}/{room}"
                    yield (replace(row, name=label, args=args) if source == PAIRS else
                           Case(label, [a, b], args, 0))
    for i, inputs in enumerate([[[7]*(LIMIT+1), []], [[], [8]*(LIMIT+1)]]):
        yield Case(f"reader {i} over capacity", inputs, [MASK, MASK, 1, 1], 0)


def gather_frames(meter):
    # Producer acceptance depends on the number of misses. A successful
    # empty gather still reaches the consumer and sends a terminator.
    for name, table, indexes in [
            ("stuff zeros", [10, 0, 7], [1, 2, 1]),
            ("stale suffix", [9], [0, 1, 0]),
            ("unsigned misses", [0, MASK], [1, 1 << 30, 0, MASK]),
            ("empty table", [], [0]), ("empty selection", [9], []), ("both empty", [], [])]:
        n = max(len(table), len(indexes))
        args = [18*n + 26, len(table) + len(indexes) + 3*n + 2, 1, 1]
        reads, words = [], []
        for j, index in enumerate(indexes):
            reads.append(4*(LIMIT+j))
            if index < len(table):
                reads.append(4*index)
                words.append(table[index])
        ok = len(words) == len(indexes)
        if ok:
            reads.extend(4*(2*LIMIT+j) for j in range(len(words)))
        out = wire(words) if ok else []
        tees = [(meter.functions[1].locals-2, index) for index in indexes]
        row = Case(name, [table, indexes], args, 4 if ok else 1, out if ok else None, out,
                   reads, stores=len(words) + len(out), tees=tees, intermediate=words,
                   handoff=[int(ok), len(words)])
        yield row
        if name == "stuff zeros":
            yield from boundaries(row)


def indexed(source, cases, meter):
    gather = source == lookup.GATHER
    assert meter.input_limit == (4096 if gather else 32)
    for i, (inputs, args, status, sent, words, stores) in enumerate(cases):
        reads = [4*(r*meter.input_limit + k) for r, k in words]
        if gather:
            selectors = inputs[1] if status else []
            scratch = [inputs[0][k] for r, k in words if r == 0]
        else:
            selectors = []
            for r, k in words:
                if r == 0:  # Probe at request + 1, then at the first hit.
                    j = (inputs[0][k] + 1) & MASK
                    selectors.append(j)
                    if j < len(inputs[1]):
                        selectors.append(inputs[1][j])
            scratch = sent
        # Both programs have one scan. Nested probes can reuse the same
        # temporary immediately before the reader maximum.
        tees = [(meter.locals - 2, x) for x in selectors]
        yield Case(f"probe {i}", inputs, args, status, sent, scratch, reads, stores=stores, tees=tees)


def talos(path, staged, meter, seed):
    def csv(xs):
        return ",".join(map(str, xs)) or "-"

    def numbers(data):
        return [] if data == "-" else list(map(int, data.split(",")))

    def pairs(data):
        values = numbers(data)
        return list(zip(values[::2], values[1::2], strict=True))

    manifest = path.with_suffix(".inputs")
    tests = []
    for s, mem in staged:
        replies = s.ack if s.route else [s.ack]
        table = csv(f"{k}:{v}" for k, v in (s.table or {}).items())
        tests.append(f"{';'.join(map(csv, mem))}|{csv(s.params)}|{csv(map(int, replies))}|{table}")
    manifest.write_text("\n".join(tests))
    cmd = ["lean", "-j1", "--run", PROBE, path, manifest, str(meter.readers), csv(meter.caps),
           str(meter.buffers[0][1])]
    if meter.packed:
        cmd.append("bytes")
    elif meter.byte_input:
        cmd.append("byte-input")
    if meter.shaped:
        cmd.append("packed")
    if seed:
        cmd.append(csv(seed))
    output = subprocess.check_output(cmd, text=True, timeout=120)
    for line in output.splitlines():
        (status, ops, stack, control, pages, reads, writes, tees, frames,
         pairs_out, ends, log, calls, lookups) = line.split()
        assert int(pages) == meter.pages
        sent = None
        if log != "-":
            offset, data = log.split("|")
            assert int(offset) == meter.scratch
            sent = numbers(data)
        loads, stores = numbers(reads), pairs(writes)
        result = Result(int(status), sent, int(ops), int(stack), int(control), len(loads), len(stores))
        slots = [numbers(frame) for frame in frames.split(";")]
        attempts = []
        if calls != "-":
            for call in calls.split(","):
                name, answer = call.split(":")
                attempts.append((name, bool(int(answer))))
        queries = []
        if lookups != "-":
            for call in lookups.split(","):
                key, answer = call.split(":")
                queries.append((int(key), None if answer == "-" else int(answer)))
        yield Observation(result, loads, stores, pairs(tees), slots, numbers(pairs_out), pairs(ends),
                          attempts, queries)


class Build(NamedTuple):
    file: Path
    source: Path
    extra: tuple
    bill: dict[str, int]
    meter: Module


def build(root, source, extra=(), baseline=False, *, compact=False):
    suffix = "-replacement" if extra else ""
    if "--packed" in extra:
        suffix = "-packed"
    if "--byte-input" in extra:
        suffix = "-byte-input"
    if extra[:1] == ("--owner",):
        suffix = "-" + extra[1]
    if source == CHAIN:
        suffix = "".join("-" + Path(provider).stem for provider in extra[2::3])
    options = ["--baseline"] if baseline else []
    if compact:
        suffix += "-compact"
        options.extend(["--min", "bytes"])
    file = root / (source.stem + suffix + ".wasm")
    caps = CAPS if source == ENTRY else ()
    text = invoke("compile", source, file, *extra, *caps, *options)
    return certified(file, source, extra, caps, text)


def certified(file, source, extra, caps=(), generated=None):
    """Check a submitted image, including one captured from the real worker."""
    text = invoke("certify", source, file, *extra, *caps)
    if generated is not None:
        assert generated == text
    if source == ENTRY:
        expect(f"input<={LIMIT} words=0 steps<=8*n + 11 cells<=n + n frames<=1 Calls<=1", text)
    meter = Module(file.read_bytes())
    expect(f"input<={meter.input_limit} words={meter.arity - meter.readers - 4}", text)
    if meter.shaped:
        expect("capacities=(" + ",".join(map(str, meter.caps)) + ")", text)
    layout = f"input_offset=0 scratch_offset={meter.scratch}"
    assert meter.packed == ("--packed" in extra)
    assert meter.byte_input == ("--byte-input" in extra)
    if meter.packed:
        layout += " element_bytes=1"
    if meter.byte_input:
        layout += " input_element_bytes=1 output_element_bytes=4"
    if meter.chain:
        if len(meter.cuts) > 1:
            offsets = ",".join(str(meter.buffers[i % 2][0]) for i in range(len(meter.cuts)-1))
            layout += f" intermediate_offset={offsets}"
        layout += " guest_frames=2"
    services = meter.ports + ([meter.lookup["name"]] if meter.lookup else [])
    expect(layout + " import=" + ",".join("lorenz." + name for name in services), text)
    bill = report(text)
    assert (file.stat().st_size, meter.locals, meter.pages) == (bill["bytes"], bill["locals"], bill["pages"])
    return Build(file, source, extra, bill, meter)


def trace(file, source, extra, sample):
    if max(map(len, sample.readers)) <= 4096:
        data = multi.wire(sample.readers)
    else:
        data = []
        for i, xs in enumerate(sample.readers):
            raw = file.with_suffix(f".reader{i}")
            raw.write_bytes(bytes(xs))
            data.extend(["--reader-bytes" if i else "--bytes", raw])
    replies = [] if sample.ack else ["--refuse"]
    if sample.route:
        refused = ",".join(name for name, yes in sample.route.items() if not yes)
        replies = ["--decline", refused] if refused else []
    if sample.table:
        replies.extend(["--lookup", ",".join(f"{k}={v}" for k, v in sample.table.items())])
    return invoke("trace", source, "--wasm", file, *data, *sample.args, *extra, *replies)


def check_prices(source, sample, meter, observed):
    # A length rejection precedes pricing. A steps denial skips every
    # assignment reserved for the subsequent cell check.
    lengths = list(map(len, sample.readers))
    n = max(lengths)
    words = sample.args[4:]
    frame = observed.slots[0]
    slots = frame[meter.arity:len(frame) - int(meter.readers > 1)]
    expected = [0] * len(slots)
    if len(slots) > 1 and all(x <= cap for x, cap in zip(lengths, meter.caps, strict=True)):
        if source == CASCADE:
            steps, _, widths = cascade_price(n, words)
            # The widths never grow. Each adjacent sum dominates every
            # later pair. The cell check saves those maxima right to left.
            peaks = [x+y if sample.args[0] >= steps else 0 for x, y in zip(widths, widths[1:])]
            expected = [*widths, *reversed(peaks), 0]
        elif source in (TOPK, TOPK_COUNT, WINDOW):
            expected = [handoff_price(source, n, words[-1])[2], 0]
        elif source == GATHER_FRAME:
            expected = [n, 0]
        elif source == TELEMETRY:
            expected = [min(lengths[1:]), 0]
        else:
            # Other schedules still require matching Talos and WABT slots.
            expected = [*slots[:-1], 0]
    if observed.handoff:
        expected[0] = observed.handoff[-1]  # first price slot reused for the actual length
    assert slots == expected, (source, sample.name, slots, expected)


def check_access(source, sample, meter, observed, pending):
    entry, *helpers = observed.slots
    size = meter.output_size
    lengths = list(map(len, sample.readers))
    middle = meter.buffers[0][0]
    reserved = meter.readers + 4
    expected = sample.params
    stopped = False
    spec = meter.lookup
    if spec and observed.handoff and observed.handoff[0]:
        # Shape failure precedes cursor initialization. A miss spends
        # one credit without advancing the cursor or changing the row.
        n = observed.handoff[1]
        stride = spec["stride"]
        if n % stride or n // stride > spec["limit"]:
            assert not observed.queries and sample.status == 1
            stopped = True
        else:
            hits = sum(v is not None for _, v in observed.queries)
            expected[0] = hits * stride
            expected[4] -= len(observed.queries)
            stopped = expected[0] != n
            if hits < len(observed.queries):
                assert stopped and sample.status == 5
                assert len(observed.queries) == hits + 1 and observed.queries[-1][1] is None
            elif stopped:
                assert sample.status == 2 and expected[4] == 0
    assert entry[:reserved] == expected[:reserved]
    assert [len(frame) for frame in observed.slots] == [
        fn.locals for fn in meter.functions[:len(observed.slots)]]
    if meter.readers > 1:
        assert entry[-1] == max(lengths)
    if meter.chain:
        check_prices(source, sample, meter, observed)
    if not sample.status:
        assert not observed.reads and not observed.writes
        assert entry[:meter.arity] == sample.params
        if not meter.chain:
            assert not any(entry[meter.arity:len(entry) - int(meter.readers > 1)])
    if meter.chain and sample.status:
        flags, counts = observed.handoff[::2], observed.handoff[1::2]
        assert entry[:meter.arity] == expected
        assert len(flags) == len(counts) == min(len(helpers), len(meter.cuts)-1)
        finished = not stopped and (not flags or bool(flags[-1]))
        assert all(flags[:-1]) and len(helpers) == len(flags) + int(finished)
        if counts:
            assert entry[meter.arity] == counts[-1]
        words = []
        for i, frame in enumerate(helpers):
            start = meter.cuts[i-1] if i else 0
            inputs = lengths[start:meter.cuts[i]]
            if i:
                inputs.insert(0, counts[i-1])
            header = [inputs[0], *sample.args[:4], *inputs[1:]]
            if i:
                header[4] -= len(observed.queries)
            assert frame[:len(header)] == header
            if len(inputs) > 1:
                assert frame[-1] == max(inputs)
            words.append(frame[len(header):meter.functions[i+1].arity])
        if sample.helper_words is not None:
            assert words == sample.helper_words
    else:
        assert not helpers and not observed.handoff
    if sample.handoff is not None:
        assert observed.handoff == sample.handoff
    if sample.reads is not None:
        assert observed.reads == sample.reads
    if sample.stores is not None:
        assert len(observed.writes) == sample.stores
    if sample.writes is not None:
        assert observed.writes == sample.writes
    if sample.tees is not None:
        assert observed.tees == sample.tees
    # A third pass can overwrite the first. Delimit accesses by the calls
    # themselves, then require a newly initialized prefix at every pass.
    assert len(observed.ends) == len(observed.slots)
    if meter.chain:
        assert observed.ends[0] == (0, 0)
    r = w = 0
    intermediate, scratch = [], []
    for i, (r_end, w_end) in enumerate(observed.ends[int(meter.chain):]):
        base, stop = meter.buffers[i % 2]
        buf = []
        for addr, word in observed.writes[w:w_end]:
            j, remainder = divmod(addr - base, size)
            assert not remainder and 0 <= j <= len(buf) and addr + size <= stop
            buf[j:j+1] = [word]  # overwriting a rolled-back word is legal
        if i == len(meter.cuts)-1:
            scratch = buf
        else:
            assert observed.handoff[2*i+1] <= len(buf)
            if not i:
                intermediate = buf
        for addr in observed.reads[r:r_end]:
            assert addr % (meter.input_size if addr < middle else size) == 0
            if addr < middle:
                reader = bisect_right(meter.offsets, addr) - 1
                assert (meter.cuts[i-1] if i else 0) <= reader < meter.cuts[i]
                assert addr - meter.offsets[reader] < meter.input_size * lengths[reader]
            elif base <= addr < stop:
                # Talos additionally checks the live count and checkpoint.
                assert pending and sample.reads is not None and addr < base + size*len(buf)
            else:
                assert i and observed.handoff[2*i-2]
                prev = meter.buffers[(i-1) % 2][0]
                assert prev <= addr < prev + size*observed.handoff[2*i-1]
        r, w = r_end, w_end
        if spec and i == 0:
            # Query effects lie strictly between private activations.
            # Check each key and store against the retained rows, even
            # when a missing key or exhaustion prevents the second call.
            for j, (key, value) in enumerate(observed.queries):
                lo = j * spec["stride"]
                assert lo + spec["stride"] <= observed.handoff[1]
                assert key == buf[lo + spec["key"]] and value == sample.table.get(key)
                assert observed.reads[r] == base + size * (lo + spec["key"])
                r += 1
                if value is not None:
                    slot = lo + spec["slot"]
                    assert observed.writes[w] == (base + size * slot, value)
                    buf[slot] = value
                    w += 1
    assert (r, w) == (len(observed.reads), len(observed.writes))
    if sample.intermediate is not None:
        assert intermediate == sample.intermediate
    if sample.scratch is not None:
        assert scratch == sample.scratch
    if sample.sent is not None:
        assert scratch[:len(sample.sent)] == sample.sent


def named_engine(file, rows):
    program = """
import {readFileSync} from 'node:fs'
import {load} from './tools/plugin.mjs'
const run = load(readFileSync(process.argv[1]))
const rows = JSON.parse(readFileSync(0, 'utf8'))
const handler = reply => typeof reply === 'boolean' ? () => reply : key => reply[key] ?? null
const callbacks = route => Object.fromEntries(
  Object.entries(route).reverse().map(([name, reply]) => [name, handler(reply)]))
console.log(JSON.stringify(rows.map(([xs, args, route]) => run(xs, args, callbacks(route)))))
"""
    cmd = [NODE, "--input-type=module", "-e", program, file]
    return json.loads(subprocess.check_output(cmd, input=json.dumps(rows), text=True, timeout=30))


def check_node_memory(file, meter, staged, stores, seed):
    """Observe the inputs and all scratch bytes, including stale regions."""
    program = """
import {readFileSync} from 'node:fs'
const [path] = process.argv.slice(1)
const module = new WebAssembly.Module(readFileSync(path))
let calls, ack
const lorenz = Object.fromEntries(WebAssembly.Module.imports(module).map(({name}) =>
  [name, (off, n) => {
    if (n === undefined) {
      const key = off >>> 0
      const value = ack[name][key] ?? null
      calls.push([name, key, value])
      return [value ?? 0, Number(value !== null)]
    }
    calls.push([name, off >>> 0, n >>> 0])
    return Number(ack[name])
  }]))
const exports = new WebAssembly.Instance(module, {lorenz}).exports
const {memory} = exports
const view = new DataView(memory.buffer)
const [entry, input, output, offsets, end, scratch, seed, rows] = JSON.parse(readFileSync(0, 'utf8'))
const stage = (size, base, xs) => xs.forEach((x, i) =>
  size === 1 ? view.setUint8(base+i, x) : view.setUint32(base+4*i, x, true))
new Uint8Array(memory.buffer).fill(0xa5, end, scratch)
stage(output, scratch, seed)
for (const [sources, params, reply] of rows) {
  sources.forEach((xs, i) => stage(input, offsets[i], xs))
  calls = []
  ack = reply
  const status = exports[entry](...params)
  console.log(JSON.stringify([status, calls, Buffer.from(memory.buffer).toString('base64')]))
}
"""
    rows = [(mem, s.params, s.services(meter)) for s, mem in staged]
    cmd = [NODE, "--input-type=module", "-e", program, file]
    first = meter.buffers[0][0]
    data = json.dumps([meter.entry, meter.input_size, meter.output_size, meter.offsets,
                       meter.input_end, first, seed, rows])
    output = subprocess.check_output(cmd, input=data, text=True, timeout=30)
    image = bytearray(meter.pages * 65536)
    image[meter.input_end:first] = bytes([0xa5]) * (first - meter.input_end)
    fmt = "B" if meter.packed else "I"
    input_fmt = "B" if meter.input_size == 1 else "I"
    struct.pack_into(f"<{len(seed)}{fmt}", image, first, *seed)
    for (s, mem), writes, line in zip(staged, stores, output.splitlines(), strict=True):
        status, calls, page = json.loads(line)
        assert status == s.status
        requested = [[meter.lookup["name"], k, v] for k, v in s.queries]
        assert calls == requested + [[port, meter.scratch, len(s.sent)] for port, _ in s.attempts]
        for i, words in enumerate(mem):
            struct.pack_into(f"<{len(words)}{input_fmt}", image, meter.offsets[i], *words)
        for address, value in writes:
            struct.pack_into("<" + fmt, image, address, value)
        assert image == b64decode(page), (file.stem, s.name)


def check(file, source, extra, bill, meter, samples, *, pending=False, owner_quotes=None,
          observations=None):
    path = file.with_suffix(".wat")
    subprocess.run(["wasm2wat", "--no-debug-names", file, "-o", path], check=True)
    code = instrument(path.read_text())
    assert samples and all(len(s.readers) == meter.readers for s in samples)
    named = meter.ports != ["publish"] or bool(meter.lookup)
    assert all((list(s.route) if s.route else ["publish"]) == meter.ports for s in samples)
    rows = [(host_input(s.readers), s.args, s.services(meter) if named else s.ack) for s in samples]
    native = named_engine(file, rows) if named else engine(file, rows)
    owning = owner_quotes is not None
    owner_abi = next(iter(owner_quotes.values()))["ownerABI"] if owning else None
    append_only = owner_abi == "append-v1"
    paths = {}
    if append_only:
        # Keep the real prefix at the host. Give the raw engines unrelated
        # words in every input slot, even on a repeated logical request.
        staged = [(s, [[(0x9E3779B9*(i+1) + j) & MASK for i in range(meter.input_limit)]])
                  for j, s in enumerate(samples)]
    else:
        staged = list(stage(samples, meter.readers))
    seed = [0xCE if meter.packed else 0xFEEDFACE] * (16 if owning else 8) if owning or pending else []
    if meter.lookup or meter.byte_input:
        low, high = meter.buffers[0]
        seed = [0xFEEDFACE] * min(8, (high-low)//4)
    matches = zip(staged, native, talos(path, staged, meter, seed), strict=True)
    caps, stores, quotes = {}, [], {}
    reader_price = source in (RANGES, COMPACT, TELEMETRY, BINS, SCAN)
    snapshot = (named or owning or pending or meter.input_size == 1 or meter.chain or reader_price or
                source in (INTERLEAVE, PAIRS, MERGE, REPEAT, VARINT))
    def address(reader, offset):
        if reader == -1:
            return offset  # pending update
        if reader < meter.readers:
            return meter.offsets[reader] + offset
        return meter.buffers[(reader-meter.readers) % 2][0] + offset

    for i, ((s, mem), node, external) in enumerate(matches):
        key = (file.stem, s.name)
        spent = len(s.queries) + len(s.attempts)
        remaining = s.args[3] - spent
        wanted = dict(status=s.status, sent=s.sent, spent=spent, remaining=remaining)
        if named:
            wanted["attempts"] = [dict(port=name, accepted=yes) for name, yes in s.attempts]
        if meter.lookup:
            wanted["queries"] = [dict(key=k, value=v) for k, v in s.queries]
        assert node == wanted, key
        reads, writes, attempts, queries = [], [], [], []
        lengths = tuple(map(len, s.readers))
        within = all(n <= cap for n, cap in zip(lengths, meter.caps, strict=True))
        if within and lengths not in caps:
            caps[lengths] = multi.request_ops(source, file, lengths, extra)
        limit = caps.get(lengths, bill["ops"])
        if within and (named or owning or meter.input_size == 1 or reader_price or source in (TOPK_COUNT, WINDOW, CASCADE, ALARMS)):
            words = tuple(s.args[4:])
            request = (lengths, words)
            if owning:
                q = owner_quotes[lengths[0]]
                assert q["guest"]["ops"] == limit
                quotes[request] = q["source"], q["guest"]
            elif (meter.input_size == 1 or named) and request not in quotes:
                raw = ",".join(map(str, lengths))
                priced = words and (meter.lookup is not None or source == FALLBACK)
                flags = ("--words", ",".join(map(str, words))) if priced else ()
                q = json.loads(invoke("certify", source, file, *extra, "--lengths", raw, *flags, "--quote-json"))
                assert q.get("ports", ["publish"]) == meter.ports
                if meter.byte_input:
                    assert q["inputElementBytes"] == 1 and q["outputElementBytes"] == 4
                    assert "elementBytes" not in q
                else:
                    assert q.get("elementBytes", 4) == meter.input_size
                if meter.lookup:
                    assert q["lookup"] == meter.lookup and q.get("words", []) == list(words)
                    if source == ALLOWANCE or source.name == "priced-window.lor":
                        names = {Path(x).name for x in extra}
                        assert q["source"] == lookup_price(source, lengths[0], words, names)
                        if "allowance-slots.lorlib" in names:
                            r = lengths[0] // 2
                            assert q["guest"]["ops"] == limit == 51*r*r + 226*r + 180, key
                    assert q["guest"]["ops"] <= limit
                else:
                    assert q["guest"]["ops"] == limit and q["source"]["calls"] == len(meter.ports)
                quotes[request] = q["source"], q["guest"]
            elif request not in quotes:
                quotes[request] = (query_quote(source, file, lengths, limit) if reader_price else
                                   word_quote(source, file, lengths[0], words, limit))
            grant, guest = quotes[request]
            if meter.byte_input and s.status:
                assert [grant[k] for k in ("steps", "cells", "frames")] == s.args[:3], key
            if meter.lookup:
                assert spent <= min(s.args[3], grant["calls"]), key
            missing = next((k for k, paid in zip(("steps", "cells", "frames"), s.args)
                            if paid < grant[k]), None)
            assert bool(missing) == (s.status == 0), key
            limit = guest["denialOps"][missing] if missing else guest["ops"]
        actual = meter.run(host_input(mem), s.params, s.ack, limit=limit, reads=reads,
                           writes=writes, pending=pending, attempts=attempts, lookup=s.table, queries=queries)
        assert external.attempts == attempts == s.attempts, key
        assert external.queries == queries == list(s.queries), key
        assert external.reads == [address(r, off) for r, off in reads], key
        assert writes == [addr for addr, _ in external.writes], key
        assert (actual.status, actual.sent) == (s.status, s.sent), key
        assert actual.stack <= bill["stack"] and actual.control <= bill["control"], key
        assert actual == external.result, (key, actual, external.result)
        if s.reaches_cap:
            assert actual.ops == limit, (key, actual.ops, limit)
        if source == SCAN and s.sent is not None:
            n, q = lengths
            # A valid key skips the error assignment. Each nonmatch
            # skips four instructions of the counter increment.
            assert actual.ops == limit - 2*q - 4*(n*q - sum(s.sent)), key
        observed = replay(code, mem, s.params, s.ack, meter, seed, s.table)
        assert observed == external, key
        check_access(source, s, meter, observed, pending)
        if observations is not None:
            observations.append(observed)
        if snapshot:
            stores.append(observed.writes)
        if not within:
            early = 6 if meter.readers == 1 else 8 + 6*(meter.readers-1)
            if meter.shaped:
                early += 4*meter.readers
                assert (actual.stack, actual.control) == (3, 1), key
            assert actual.status == 0 and actual.ops == early, key
        if i == 0:
            print(f"{file.stem}: {actual.ops} ops, {actual.loads} loads, {actual.stores} stores, "
                  f"certified limit {bill['ops']}")
        if owning:
            # The typed procedure evaluator supplies the reference here.
            if append_only:
                assert actual.loads == 0, key
                assert observed == paths.setdefault((tuple(s.params), s.ack), observed), key
            elif owner_abi == "extend-v1":
                # The destination prefix is private even on a repeated call.
                request = tuple(s.readers[0]), tuple(s.params), s.ack
                assert observed == paths.setdefault(request, observed), key
            continue
        # The trace command identifies packed storage from the submitted module.
        text = trace(file, source, () if meter.input_size == 1 else extra, s)
        data = "none" if s.sent is None else json.dumps(s.sent, separators=(",", ":"))
        expect(f"status={s.status} sent={data} spent={spent} remaining={remaining}", text)
        if meter.lookup:
            log = ",".join(f"{k}:{'missing' if v is None else v}" for k, v in s.queries)
            expect(f"queries=[{log}]", text)
            if not s.status:
                expect("work=0 cells=0 frames=0", text)
            elif len(meter.cuts) == 2 and s.intermediate is not None and s.scratch is not None:
                # In-place replies never allocate an extra scratch word.
                cells = sum(lengths) + len(s.intermediate) + len(s.scratch)
                expect(f"cells={cells} frames=1", text)
                work = int(text.partition("work=")[2].split()[0])
                assert 0 < work <= grant["steps"] and cells <= grant["cells"], key
        if named:
            log = ",".join(f"{port}={'accepted' if ok else 'refused'}" for port, ok in s.attempts)
            expect(f"attempts=[{log}]", text)
        expect(f"ops={actual.ops} stack={actual.stack} control={actual.control}", text)
        if s.work is not None:
            # Each attempt pays for the split and call. Exhaustion adds
            # one failed split, including after a previous refusal.
            work = s.work + 2*len(s.attempts) + (s.status == 2)
            expect(f"work={work} cells={sum(lengths) + len(s.scratch)} frames=1", text)
        if source in (BINS, SCAN, ALARMS):
            check_usage(source, s, text)
        elif reader_price and s.sent is not None:
            # Successful validation spends seven of the ten steps per timestamp.
            steps, cells = range_price(lengths, meter.chain)
            expect(f"work={steps-3*lengths[0]} cells={cells} frames=1", text)
    if snapshot:
        check_node_memory(file, meter, staged, stores, seed)
    print(f"{file.stem}: {len(rows)} calls agreed")
    return caps


def counted(source, meter, fused=False):
    if source == REPEAT:
        assert meter.input_limit == 3276
        inputs = [[2, 7, 3, 42], [1, 0, 8, MASK], [8, MASK, 8, 0], [],
                  [1, 7, 2], [3, 0, 9, 7, 1, 3], [MASK, 7], [0]*3276]
    else:
        assert meter.input_limit == 2730
        edges = [x for k in (7, 14, 21, 28) for x in (2**k - 1, 2**k)]
        inputs = [[0, 1, 624485, MASK], [MASK]*4, [0]*4, edges, []]
    for i, words in enumerate(inputs):
        n = len(words)
        tees = []
        if source == REPEAT:
            steps, cells = 41*n + 13, 5*n
            out = unpack(words)
            # An invalid count stops the scan before the following value.
            # An orphaned count leaves the preceding complete pairs in scratch.
            stop = next((j for j in range(0, n, 2) if not 1 <= words[j] <= 8), n)
            pairs = words[:stop - stop % 2]
            scratch = unpack(pairs)
            assert scratch is not None
            loads = min(n, stop + 1)
            if fused:
                # The private countdown saves the decremented value for every store.
                tees = [(meter.locals - 1, k) for c in pairs[::2] for k in reversed(range(c))]
        else:
            steps, cells = 70*n + 7, 6*n
            out = scratch = leb128(words)
            loads = n
        expect(f"n={n} steps<={steps} cells<={cells} frames<=1", invoke("price", source, n))
        row = Case(f"repeat {i}", [words], [steps, cells, 1, 1], 4 if out is not None else 1,
                   out, scratch, list(range(0, 4*loads, 4)), stores=len(scratch), tees=tees,
                   reaches_cap=not n or (source == VARINT and words == [MASK]*4))
        yield row
        if not i:
            yield from boundaries(row)
    yield Case("over capacity", [[1]*(meter.input_limit+1)], [MASK, MASK, 1, 1], 0)


def check_request_cap(built, lengths, cap, extra=()):
    options = ["--lengths", ",".join(map(str, lengths)), *extra, "--request-ops"]
    invoke("certify", built.source, built.file, *options, cap)
    expect("--request-ops allows", invoke("certify", built.source, built.file,
                                         *options, cap-1, reject=True))


def check_repeats(folder):
    ref = folder / "baseline"
    ref.mkdir()
    baseline = build(ref, REPEAT, baseline=True)
    fused = build(folder, REPEAT)
    unrolled = build(folder, VARINT)
    compact = build(folder, VARINT, compact=True)
    assert fused.bill["bytes"] < baseline.bill["bytes"]
    assert compact.bill["bytes"] < unrolled.bill["bytes"]
    assert [sum(op == "i32.shr_u" for op, _ in b.meter.code) for b in (unrolled, compact)] == [4, 1]
    prices = []
    for built in (baseline, fused, unrolled, compact):
        rows = list(counted(built.source, built.meter, built is fused))
        caps = check(*built, rows)
        cap = caps[(4,)]
        check_request_cap(built, (4,), cap)
        prices.append(cap)
    old, new, fast, small = prices
    assert new < old and fast < small
    print(f"Four-word unpack ceilings fell from {old} to {new}. Varint uses {fast} or {small} for --min bytes.")


def check_chains(folder, baseline):
    builds = []
    for first, last in product(((), SWAP), ((), multi.SWAP)):
        built = build(folder, CHAIN, first + last, baseline)
        meter = built.meter
        assert (meter.chain, meter.readers, meter.cut, meter.input_limit, meter.scratch) == (True, 2, 1, 512, 6144)
        builds.append((built, bool(last)))
    assert len({b.file.read_bytes() for b, _ in builds}) == 4
    for built, replacement in builds:
        check(*built, list(chains(replacement)))


def stores_at(base, xs):
    return [(base + 4*j, x) for j, x in enumerate(xs)]


def range_price(lengths, packet=False):
    t, l, h = lengths
    pairs = min(l, h)
    steps = 10*t + pairs*(8*t.bit_length() + 36) + 16
    cells = t + l + h + pairs
    # Dispatch send16, retaining the counts while the packet is written.
    return (steps + 9*pairs + 5, cells + 2*pairs) if packet else (steps, cells)


def query_quote(source, file, lengths, limit):
    if source in (BINS, SCAN):
        steps, cells, width = frequency_price(source, *lengths)
    else:
        steps, cells = range_price(lengths, source == TELEMETRY)
        width = min(lengths[1:]) if source == TELEMETRY else None
    extra = f" intermediate<={width}" if width is not None else ""
    expect(f"steps<={steps} cells<={cells} frames<=1 Calls<=1{extra}", invoke("price", source, *lengths))
    raw = ",".join(map(str, lengths))
    q = json.loads(invoke("certify", source, file, "--lengths", raw, "--quote-json"))
    assert q["lengths"] == list(lengths)
    assert q["source"] == dict(steps=steps, cells=cells, frames=1, calls=1)
    assert q["guest"]["frames"] == (2 if width is not None else 1)
    assert max(q["guest"]["denialOps"].values()) <= q["guest"]["ops"] == limit
    return q["source"], q["guest"]


def partition(times, key, reads):
    """Record the exact probes, including those on a batch that cannot publish."""
    lo, hi = 0, len(times)
    while lo < hi:
        mid = (lo + hi) // 2
        reads.append(4*mid)
        if times[mid] < key:
            lo = mid + 1
        else:
            hi = mid
    return lo


def range_cases(meter):
    cases = [
        ("duplicates", [0, 0, 2, 2, 2, 1 << 31, MASK, MASK],
         [0, 2, 2, 3, 1 << 31, MASK], [0, 2, MASK, 2, MASK, MASK]),
        ("stale suffix", [0, 1], [2, 0], [2, MASK]),
        ("more queries", [7], [7, 8, 0, 1], [7, 8, 7, MASK]),
        ("empty table", [], [0, MASK], [MASK, MASK]),
        ("empty", [], [], []),
        ("empty queries", [4, 5], [], []),
        ("out of order", [0, 7, 1, 8, 9], [7, 2], [7, 9]),
        ("missing high", [5, 6], [0, 5], [6]),
        ("missing low", [5, 6], [5], [5, 6]),
        ("three bits", list(range(7)), [0], [7]),
        ("four bits", list(range(8)), [0], [7]),
    ]
    if meter.shaped:
        # Fill every input region and write the last word of the only page.
        if meter.chain:
            # Straddle the byte boundary, then count the whole table and
            # query the final timestamp alone. Keep --bytes input possible.
            times = [0]*255 + [1]*256 + [2]*257
            times += [3]*(meter.caps[0]-len(times)-1) + [255]
            cases.append(("full page", times, [0, 1, 2]+[0]*124+[254], [0, 1, 2]+[255]*125))
        else:
            cases.append(("full page", [0]*15999+[255], [0]*127+[254], [1]*127+[255]))
        cases.append(("after full page", [0], [255], [255]))
    else:
        cases.append(("full table", [i//2 for i in range(LIMIT)], [0], [0]))
    for name, times, lows, highs in cases:
        inputs = [times, lows, highs]
        args = [*range_price(list(map(len, inputs)), meter.chain), 1, 1]
        reads, scratch = [], []
        valid = len(lows) == len(highs)
        for i, x in enumerate(times):
            reads.append(4*i)
            if i and x < times[i-1]:
                valid = False
                break
        # Only the validation scan breaks. The zipped scan still runs both
        # searches on every complete pair and leaves its result in scratch.
        for j, (a, b) in enumerate(zip(lows, highs)):
            reads.extend([meter.offsets[1]+4*j, meter.offsets[2]+4*j])
            left = partition(times, a, reads)
            right = partition(times, b+1, reads)  # Python successor can reach 2^32
            scratch.append(right-left if a <= b else 0)
        sent = [sum(a <= t <= b for t in times) for a, b in zip(lows, highs)] if valid else None
        writes = stores_at(meter.buffers[0][0], scratch)
        if meter.chain:
            # Even an invalid producer can have emitted private counts.
            # Only success permits send16 to read them and emit the packet.
            counts = scratch
            if sent is not None:
                reads.extend(addr for addr, _ in writes)
                sent = list(b"".join(n.to_bytes(2, "big") for n in sent))
            scratch = sent or []
            writes.extend(stores_at(meter.scratch, scratch))
            row = Case(name, inputs, args, 4 if valid else 1, sent, scratch, reads,
                       intermediate=counts, handoff=[int(valid), len(counts)], writes=writes)
        else:
            row = Case(name, inputs, args, 4 if valid else 1, sent, scratch, reads,
                       writes=writes, reaches_cap=name == "empty")
        yield row
        if name == "duplicates":
            yield from boundaries(row)
    for i, cap in enumerate(meter.caps):
        inputs = [[0], [0], [0]]
        inputs[i] = [0]*(cap+1)
        yield Case(f"reader {i} over capacity", inputs, [MASK]*4, 0)


def check_ranges(folder, baseline, source):
    built = build(folder, source, baseline=baseline)
    meter = built.meter
    assert meter.readers == 3 and meter.pages == 1
    if source == TELEMETRY:
        assert meter.shaped and meter.caps == [15744, 128, 128]
        assert meter.offsets == [0, 62976, 63488] and meter.cuts == (3, 3)
        assert meter.buffers == ((64000, 64512), (64512, 65536)) and meter.scratch == 64512
        full = tuple(meter.caps)
    elif source == COMPACT:
        assert meter.shaped and meter.caps == [16000, 128, 128]
        assert meter.offsets == [0, 64000, 64512] and meter.scratch == 65024
        assert built.bill["ops"] == (650252 if baseline else 470540)
        full = tuple(meter.caps)
    else:
        assert not meter.shaped and meter.caps == [LIMIT]*3 and meter.scratch == 12*LIMIT
        full = (LIMIT, 1, 1)
    caps = check(*built, list(range_cases(meter)))
    for lengths in ((8, 6, 6), (1, 4, 4), full):
        check_request_cap(built, lengths, caps[lengths])
        print(f"{source.stem}: {lengths} ceiling {caps[lengths]}")


def check_packed_route(folder, baseline):
    # Telemetry consumes all three external readers in its first pass.
    # Here each pass takes another external reader, including the last.
    source = folder / "packed-route.lor"
    source.write_text(INDEPENDENT.replace("upto 8", "upto (2,5,1,8,3)"))
    built = build(folder, source, baseline=baseline)
    m = built.meter
    assert m.shaped and m.caps == [2, 5, 1, 8, 3] and m.cuts == (1, 2, 3, 4, 5)
    assert m.offsets == [0, 8, 28, 32, 64] and m.buffers[0] == (76, 88)
    inputs = [[10*i+j for j in range(n)] for i, n in enumerate(m.caps, 1)]
    writes = [pair for i, xs in enumerate(inputs) for pair in stores_at(76 if i%2 == 0 else 88, xs)]
    exact = Case("late readers", inputs, [6*19+62, 19+11, 1, 1], 4, inputs[-1], inputs[-1],
                 list(range(0, 76, 4)), intermediate=inputs[0], writes=writes,
                 handoff=[1, 2, 1, 5, 1, 1, 1, 8])
    over = Case("last reader over capacity", [*inputs[:-1], [1]*4], [MASK]*4, 0)
    check(*built, [exact, over])


def histogram_access(xs, base, dest):
    bins = [0] * len(xs)
    reads = list(range(base, base + 4*len(xs), 4))
    writes = stores_at(dest, bins)
    for j, x in enumerate(xs):
        reads.append(base + 4*j)
        if x < len(xs):
            addr = dest + 4*x
            reads.append(addr)
            bins[x] += 1
            writes.append((addr, bins[x]))
    return reads, writes


def frequency_cases(source, meter):
    samples = [
        ([0, 3, 0, 1], [3, 0, 0]), ([0, 3, 0, 1], [3, 4, 0]),
        ([1, 1, MASK, 1], [MASK, 2]), ([MASK]*4, [3, 0]),
        ([0], [0]*128), ([], []), ([], [0]), ([MASK], []),
    ]
    samples += [(xs, [0]*q) for q in range(1, 5) for xs in ([0]*64, list(range(64)))]
    for i, (events, indexes) in enumerate(samples):
        n, q = len(events), len(indexes)
        steps, cells, width = frequency_price(source, n, q)
        sent = answers(events, indexes)
        # Predict provisional writes even after a missing key. The gather
        # skips that key. The rescan still writes its count in private.
        reads, writes, out = [], [], []
        bins = None
        if source == BINS:
            bins = update.histogram(events)
            reads, writes = histogram_access(events, 0, 32768)
        for j, key in enumerate(indexes):
            reads.append(32256 + 4*j)
            if bins is None:
                reads.extend(range(0, 4*n, 4))
                out.append(events.count(key))
            elif key < n:
                reads.append(32768 + 4*key)
                out.append(bins[key])
        writes.extend(stores_at(meter.scratch, out))
        exact = not q if bins is None else sent is not None and all(x < n for x in events)
        row = Case(f"frequencies {i}", [events, indexes], [steps, cells, 1, 1],
                   1 if sent is None else 4, sent, out, reads, intermediate=bins,
                   handoff=[1, width] if bins is not None else [], writes=writes, reaches_cap=exact)
        yield row
        if not i:
            yield from boundaries(row)
    # Both offers must fail at full lengths with the cheaper step grant
    # and the cheaper cell grant. No million-visit scan is needed.
    yield Case("mixed grants", [[0]*8064, [0]*128], [105619, 8320, 1, 1], 0)
    yield Case("too many events", [[0]*8065, []], [MASK]*4, 0)
    yield Case("too many indexes", [[0], [0]*129], [MASK]*4, 0)


def check_frequencies(folder, baseline):
    for source in (BINS, SCAN):
        built = build(folder, source, baseline=baseline)
        m = built.meter
        assert m.pages == 1 and m.caps == [8064, 128] and m.offsets == [0, 32256]
        if source == BINS:
            assert m.cuts == (1, 2) and m.buffers[0] == (32768, 65024) and m.scratch == 65024
        else:
            assert not m.chain and m.scratch == 32768
        caps = check(*built, list(frequency_cases(source, m)), pending=source == BINS)
        for (n, q), cap in caps.items():
            expected = 60*n + 33*q + 120 + int(baseline) if source == BINS else (22*n + 39)*q + 71
            assert cap == expected
        assert built.bill["ops"] == caps[8064, 128]
        for lengths in ((64, 2), (64, 3), (8064, 128)):
            check_request_cap(built, lengths, caps[lengths])


def alarm_price(n, slots):
    return 29*n + 3874, n + min(slots, 256)


def alarms(base):
    data = [1, 5, 4, 7, MASK]
    samples = [(data, 5, 4), (data, 5, 3), ([], 0, 0), ([], 0, 1), ([], 0, 2),
               ([MASK], MASK, 1), ([0, 0], 0, 2), ([1]*255, 1, 255), ([1]*255, 1, 256),
               ([1]*256, 1, MASK), ([0], 1, 2)]
    for j, (xs, floor, slots) in enumerate(samples):
        n, limit = len(xs), min(slots, 256)
        args = [*alarm_price(n, slots), 1, 1, floor, slots]
        hits = [i for i, x in enumerate(xs) if x >= floor]
        reads = list(range(0, 4*n, 4))
        if len(hits) >= limit:
            out = [1, len(hits)][:limit]
            writes = stores_at(base, out)
        else:
            out = [0, *hits]
            writes = stores_at(base, [0]*len(out))
            addr = base
            for i, x in enumerate(xs):
                reads.append(4*i)
                if x >= floor:
                    addr += 4
                    reads.append(addr)
                    writes.append((addr, i))
        valid = slots >= 2
        row = Case(f"alarms {j}", [xs], args, 4 if valid else 1, out if valid else None,
                   out, reads, writes=writes, handoff=[], helper_words=[[floor, slots]])
        yield row
        if not j:
            yield from word_boundaries(row)
    full = Case("capacity", [[0]*16128], [*alarm_price(16128, 64), 1, 1, 1, 64], 4, [0])
    for i in range(3):
        yield shortfall(full, i)
    yield Case("too many samples", [[0]*16129], [MASK, MASK, 1, 1, 1, 64], 0)


def check_alarms(folder, baseline):
    built = build(folder, ALARMS, baseline=baseline)
    m = built.meter
    assert m.pages == 1 and m.chain and m.cuts == (1,) and m.caps == [16128]
    assert m.scratch == 64512 and m.buffers[0] == (64512, 65536)
    caps = check(*built, list(alarms(m.scratch)), pending=True)
    for (n,), cap in caps.items():
        assert cap == 69*n + (9839 if baseline else 7793)
    assert built.bill["ops"] == caps[16128,]
    for n, words in ((5, "5,4"), (16128, "1,64")):
        check_request_cap(built, [n], caps[n,], ("--words", words))


def check_usage(source, row, text):
    """Predict executed source work and the live scratch peak separately from admission."""
    if not row.status:
        expect("work=0 cells=0 frames=0", text)
        return
    xs = row.readers[0]
    n = len(xs)
    cells = sum(map(len, row.readers)) + len(row.scratch)
    if source == ALARMS:
        floor, slots = row.args[4:]
        hits, width = sum(x >= floor for x in xs), min(slots, 256)
        work = 27 + 5*n + 4*hits  # setup and first scan
        if hits >= width:
            work += 9*(width > 0) + 6*(width > 1)
        else:
            # A spare slot triggers a break. An exact fill below 256
            # pays only the last countdown test. At 256 the loop ends.
            work += 14 + 9*n + 26*hits
            work += 10 if width > hits+1 else 2 if width < 256 else 0
    else:
        keys = row.readers[1]
        work = frequency_price(source, n, len(keys))[0] - 2
        if source == BINS:
            cells += n  # the private histogram is still live
        else:
            work -= sum(2*(key < n) + 4*(n-xs.count(key)) for key in keys)
    work += (row.status >= 2) + (row.status >= 3)  # credit check and host attempt
    expect(f"work={work} cells={cells} frames=1", text)


def pipeline_cases(source, meter):
    hist = source == pipeline.HIST
    limit, count = (4095, 1) if hist else (512, 2)
    low = 4 * count * limit
    high = low + 4*(2*limit + 2)
    assert (meter.cuts, meter.input_limit, meter.pages) == ((1, count, count), limit, 1)
    assert meter.scratch == low and meter.buffers[0] == (low, high)

    if hist:
        cases = [(keys, [], 0) for keys in ([2, 0, 2, 9], [0, 0], [MASK, 1, 0, 0], [1], [])]
    else:
        # Two rejections after provisional writes. In the fourth case the
        # previous matching policy row is still in memory beyond the prefix.
        cases = list(islice(multi.batches(), 4))
        cases += [([0, 3, 0, 7], [0, 10], 10), ([7, 1]*4, [7, 4], 4),
                  ([7, 1], [0, 0]*255 + [7, 1], 1), ([], [], 0)]
    for i, (xs, policy, total) in enumerate(cases):
        raw = wire(xs)
        n, p = len(raw), len(policy)
        reads = list(range(0, 4*n, 4))
        writes = stores_at(low, xs)
        if hist:
            inputs, words = [raw], []
            args = [31*n+32, 4*n+2, 1, 1]
            result = mid = update.histogram(xs)
            loads, updates = histogram_access(xs, low, high)
            reads.extend(loads)
            writes.extend(updates)
        else:
            inputs, words = [raw, policy], [total]
            args = [21*n*n + 10*n*p + 55*n + 53, 4*n+p+2, 1, 1, total]
            result = multi.payout(xs, policy, total)
            # Payout writes the grouped amounts even when a cap rejects them.
            sums = {}
            for j in range(0, len(xs), 2):
                key = xs[j]
                sums[key] = (sums.get(key, 0) + xs[j+1]) & MASK
                reads.append(low + 4*j)
                reads.extend(range(low, low + 4*len(xs), 4))
                for k in range(0, p, 2):
                    reads.extend([4*(limit+k), 4*(limit+k+1)])
                    if policy[k] == key:
                        break
                reads.append(low + 4*(j+1))
            mid = [x for pair in sums.items() for x in pair]
            writes.extend(stores_at(high, mid))
        ok = result is not None
        out = wire(result) if ok else []
        if ok:
            reads.extend(range(high, high + 4*len(mid), 4))
            writes.extend(stores_at(low, out))
        row = Case(f"pass three {i}", inputs, args, 4 if ok else 1, out if ok else None,
                   out, reads, intermediate=xs, handoff=[1, len(xs), int(ok), len(mid)],
                   writes=writes, helper_words=[[], words] + ([[]] if ok else []))
        yield row
        if not i:
            yield from boundaries(row)

    # An invalid escape returns before the second pass, even at capacity.
    args = [MASK, MASK, 1, 1] + ([] if hist else [0])
    for n in (3, limit):
        raw = [9, 0, 3] + [7]*(n-3)
        yield Case("bad frame", [raw] if hist else [raw, [7, 1]], args, 1,
                   scratch=[], reads=list(range(0, 4*n, 4)), intermediate=[9],
                   handoff=[0, 1], writes=[(low, 9)], helper_words=[[]])
    for i in range(count):
        inputs = [[0, 1]] if hist else [[0, 1], []]
        inputs[i] = [7]*(limit+1)
        yield Case(f"reader {i} over capacity", inputs, args, 0)


def check_pipelines(folder, baseline):
    for source in (pipeline.PAYOUT, pipeline.HIST):
        built = build(folder, source, baseline=baseline)
        rows = list(pipeline_cases(source, built.meter))
        caps = check(*built, rows, pending=source == pipeline.HIST)
        lengths = tuple(map(len, rows[0].readers))
        cap = caps[lengths]
        check_request_cap(built, lengths, cap)
        print(f"{source.stem}: {lengths} ceiling {cap}")


def histograms(meter):
    assert meter.input_limit == 8192 and meter.scratch == 32768
    for i, xs in enumerate(([0, 0, 0, 3], [2, 0, 2, 9], [1 << 30, MASK, 2], [1], [0], [])):
        n = len(xs)
        steps, cells = 13*n + 10, 2*n
        expect(f"steps<={steps} cells<={cells} frames<=1", invoke("price", update.HIST, n))
        out = update.histogram(xs)
        reads, writes = histogram_access(xs, 0, meter.scratch)
        tees = [(meter.locals-1, x) for x in xs]
        row = Case(f"histogram {i}", [xs], [steps, cells, 1, 1], 4, out, out, reads,
                   tees=tees, writes=writes, reaches_cap=all(x < n for x in xs))
        yield row
        if not i:
            yield from boundaries(row)
    yield Case("over capacity", [[7]*(meter.input_limit+1)], [MASK, MASK, 1, 1], 0)


def guarded(meter):
    assert meter.input_limit == 4 and meter.scratch == 16
    # Word 0 is committed. Word 2 physically contains 13 after rollback.
    # The pending word 1 is overwritten at byte 20 only on a hit.
    for i, keep in product((1, 0, 2, 3, (1 << 30) + 1, MASK), (1, 0)):
        hit = int(i == 1)
        out = [7] + ([19 if hit else 17] if keep else []) + [hit]
        writes = [(16, 7), (20, 11), (24, 13), (20, 17)]
        if hit:
            writes.append((20, 19))
        writes.append((24 if keep else 20, hit))
        row = Case(f"guard {i}/{keep}", [[]], [35, 5, 1, 1, i, keep], 4, out,
                   out if keep else [7, hit, 13], [20]*hit, tees=[(meter.locals-1, i)],
                   writes=writes, reaches_cap=bool(hit))
        yield row
        if hit and keep:
            yield from boundaries(row)


def deltas():
    # Distinct initial samples expose swapped arguments. The two copies of
    # "previous" change independently and stay untouched on the empty scan.
    for i, (xs, start, restore) in enumerate([
            ([0, MASK, 0, 1 << 31], MASK, MASK), ([9, 8, 3, 4], 2, 5),
            ([0, MASK, MASK], 1, 0), ([7], 7, 0), ([], 17, 42)]):
        n = len(xs)
        steps, cells = 20*n + 12, 3*n
        expect(f"steps<={steps} cells<={cells} frames<=1 Calls<=1 intermediate<={n}",
               invoke("price", DELTA, n))
        codes = [(x-y) & MASK for x, y in zip(xs, [start, *xs[:-1]])]
        out = [(x-start+restore) & MASK for x in xs]
        words = [[xs[-1] if xs else start], [out[-1] if out else restore]]
        reads = [base + 4*j for base in (0, 21844) for j in range(n)]
        row = Case(f"delta {i}", [xs], [steps, cells, 1, 1, start, restore], 4, out, out,
                   reads, stores=2*n, intermediate=codes, handoff=[1, n], helper_words=words,
                   reaches_cap=True)
        yield row
        if not i:
            yield from boundaries(row)


def check_direct_count(folder, baseline):
    source = ENTRY.parent / "recent.lor"
    built = build(folder, source, baseline=baseline)
    data = [7, 9, 43, MASK, 3]
    rows = []
    for xs, count in [(data, 3), (data, 0), (data, MASK), ([], MASK), (list(range(513)), MASK)]:
        n = len(xs)
        steps, cells = 11*n + 15, 2*n
        expect(f"n={n} words=[{count}] steps<={steps} cells<={cells} frames<=1 Calls<=1",
               invoke("price", source, n, "--words", count))
        out = xs[::-1][:count]
        reads = [4*(n-i-1) for i in range(len(out))]
        row = Case(f"reverse {n}/{count}", [xs], [steps, cells, 1, 1, count], 4,
                   out, out, reads, writes=stores_at(built.meter.scratch, out),
                   reaches_cap=not baseline and count >= n)
        rows.append(row)
        if count == 3:
            rows.extend(boundaries(row))
        elif n == 513:
            rows.append(shortfall(row, 0))
    rows.append(Case("over capacity", [[1]*(LIMIT+1)], [MASK]*5, 0))
    caps = check(*built, rows)
    if not baseline:
        # A successful full scan witnesses 32 instructions per word and 64 fixed.
        caps[(10,)] = multi.request_ops(source, built.file, [10])
        assert all(cap == 32*n + 64 for (n,), cap in caps.items())
        assert built.bill["ops"] == 32*LIMIT + 64
        check_request_cap(built, [10], caps[(10,)])
        print(f"{source.stem}: " + ", ".join(f"n={n} ceiling {c}" for (n,), c in sorted(caps.items())))


def scan_steps(n, cap, body):
    # One test is included in the fixed price. At most cap-1 more can run.
    return body*min(n, cap) + 2*min(n, cap-1)


def handoff_price(source, n, count):
    # Keep the producer's full work even when a bad interval or count
    # returns no words. The original top-k client prices every count alike.
    m = min(n, 512) if source == TOPK else min(n, 512, count)
    if source == WINDOW:
        steps = scan_steps(n, 512, 10) + 42 + m*(10*m + 14)
    else:
        steps = 240*n + m*(11*m + 16) + 2668
    return steps, n + 2*m, m


def cascade_price(n, words):
    # The fourth argument filters rises. It never bounds a length.
    size = n
    widths = []
    for k, limit in zip((*words[:3], *words[4:]), (512, 384, 256, 160, 512), strict=True):
        size = min(size, k, limit)
        widths.append(size)
    a, b, c, d, k = widths
    # A scan's input bound is the preceding width, before applying its own count.
    scans = (scan_steps(n, 512, 9) + scan_steps(a, 384, 12) +
             scan_steps(b, 256, 17) + scan_steps(c, 160, 23))
    return 2740 + scans + 240*d + k*(11*k + 16), n + a + b, widths


def word_quote(source, file, n, words, uniform):
    if source == ALARMS:
        steps, cells = alarm_price(n, words[-1])
        m, tighter = None, False  # The final cap saves cells only.
    elif source == CASCADE:
        steps, cells, widths = cascade_price(n, words)
        m = ",".join(map(str, widths))
        tighter = widths[-1] < min(n, 160)
    else:
        steps, cells, m = handoff_price(source, n, words[-1])
        tighter = m < min(n, 512)
    raw = ",".join(map(str, words))
    extra = "" if m is None else f" intermediate<={m}"
    expect(f"n={n} words=[{raw}] steps<={steps} cells<={cells} frames<=1 Calls<=1{extra}",
           invoke("price", source, n, "--words", raw))
    quote = json.loads(invoke("certify", source, file, "--lengths", n, "--words", raw, "--quote-json"))
    assert quote["schema"] == "lorenz.plugin.v2" and quote["lengths"] == [n]
    assert quote["words"] == list(words)
    assert quote["source"] == dict(steps=steps, cells=cells, frames=1, calls=1)
    assert max(quote["guest"]["denialOps"].values()) <= quote["guest"]["ops"] <= uniform
    if tighter:
        assert quote["guest"]["ops"] < uniform
    if source == ALARMS:
        assert quote["guest"]["frames"] == 2 and quote["guest"]["ops"] == uniform
    return quote["source"], quote["guest"]


def word_boundaries(row):
    yield from boundaries(row)
    # Increase just the count. The old grant must now deny before the first call.
    args = [*row.args[:-1], row.args[-1]+1]
    yield Case("changed count at old grant", row.readers, args, 0)


def windows(meter):
    data = [4, 2, 1, 2, 5]
    base = 4*meter.input_limit
    cases = [(data, 1, 3), (data, 1, 4), (data, 3, 1), (data, 3, 3),
             (data, 5, 0), (data, MASK, 0), ([MASK, 0], 0, MASK), ([], 0, 0)]
    # Keep the consumer at one word while the producer's scan price saturates.
    cases.extend((list(range(n)), n-1, 1) for n in (511, 512, 513))
    for xs, start, count in cases:
        n = len(xs)
        steps, cells, _ = handoff_price(WINDOW, n, count)
        args = [steps, cells, 1, 1, start, count]
        valid = count <= 512 and start + count <= n
        part = xs[start:start+count] if valid else []
        out = list(dict.fromkeys(part))
        reads = [4*(start+i) for i in range(len(part))]
        for j, x in enumerate(part):
            reads.append(base + 4*j)
            reads.extend(base + 4*i for i in range(part.index(x)+1))
        row = Case(f"window {start},{count}", [xs], args, 4 if valid else 1,
                   out if valid else None, out, reads, intermediate=part,
                   writes=stores_at(base, part) + stores_at(meter.scratch, out),
                   handoff=[int(valid), len(part)], helper_words=[[start, count]] + ([[]] if valid else []))
        yield row
        if (start, count) == (1, 3):
            yield from word_boundaries(row)
        elif n >= 511:
            yield shortfall(row, 0)


def selection(xs, request, origin, bins, dest):
    """Predict the final two passes, including every pending overwrite."""
    out = sorted(xs, reverse=True)[:request] if request <= 512 else []
    if not out:
        return [], [], [], [], 0
    floor = out[-1]
    selected = [floor]*len(out)
    addrs = [bins + 4*j for j in range(len(out))]
    reads = list(range(origin, origin + 4*len(xs), 4))*32
    writes = list(zip(addrs, selected))
    pos = 0
    for j, x in enumerate(xs):
        reads.append(origin + 4*j)
        if x > floor:
            reads.append(addrs[pos])
            writes.append((addrs[pos], x))
            selected[pos] = x
            pos += 1
    for j, x in enumerate(out):
        reads.extend([addrs[j], *addrs])
        writes.append((dest + 4*j, x))
    return out, selected, reads, writes, pos


def topk(meter, baseline, source=TOPK):
    data = [8, 3, 9, 4]
    inputs = [(data, 3), ([MASK, 0, 1 << 31, MASK, 1 << 31], 4),
              ([0, 0, 3], 512), ([], 1), ([8], 0), ([7], 513), ([1], MASK)]
    if source == TOPK_COUNT:
        inputs = [(data, 3), (data, 4), (data, 0), ([MASK, 0, 1 << 31], 512), ([7], MASK)]
    for xs, request in inputs:
        n = len(xs)
        steps, cells, m = handoff_price(source, n, request)
        if source == TOPK:
            expect(f"steps<={steps} cells<={cells} frames<=1 Calls<=1 intermediate<={m}",
                   invoke("price", TOPK, n))
        valid = request <= 512
        out, selected, reads, writes, updates = selection(xs, request, 0, 4*meter.input_limit, meter.scratch)
        k, cursor = len(out), meter.functions[1].locals - 1
        tees = [] if baseline else [(cursor-1, j) for j in reversed(range(k))]
        tees.extend((cursor, j) for j in range(updates))
        row = Case(f"top {request}", [xs], [steps, cells, 1, 1, request], 4 if valid else 1,
                   out if valid else None, out, reads, tees=tees, writes=writes, intermediate=selected,
                   handoff=[int(valid), k], helper_words=[[request], []] if valid else [[request]])
        yield row
        if request == 3:
            yield from word_boundaries(row) if source == TOPK_COUNT else boundaries(row)


def cascades(meter):
    low, high = 4*LIMIT, meter.scratch
    assert len(meter.cuts) == 6 and meter.functions[0].locals == meter.arity + 10
    rows = list(islice(readings(), 7))
    rows.append(sensor([MASK, 80000, 1, 2, 0, 45, 17, 0], [MASK, MASK, MASK, 2, MASK, 1]))
    for i, (data, words, (steps, cells, _), expected) in enumerate(rows):
        a, b, c, floor, d, request = words
        recent = data[::-1][:min(512, a)]
        clean = [min(x, 65535) for x in recent[:min(384, b)] if x != MASK]
        samples = clean[:min(256, c)]
        smooth = [(x+y)//2 for x, y in zip(samples, samples[1:])]
        means = smooth[:min(160, d)]
        jumps = [x-y for x, y in zip(means, means[1:]) if x > y and x-y >= floor]
        out, bins, reads, writes, _ = selection(jumps, request, high, low, high)
        valid = request <= 512
        assert expected == (out if valid else None)
        loads = [4*(len(data)-j-1) for j in range(len(recent))]
        for base, n in [(low, min(len(recent), 384, b)), (high, len(samples)), (low, len(means))]:
            loads.extend(base + 4*j for j in range(n))
        stores = (stores_at(low, recent) + stores_at(high, clean) +
                  stores_at(low, smooth) + stores_at(high, jumps))
        pairs = [1, len(recent), 1, len(clean), 1, len(smooth), 1, len(jumps), int(valid), len(bins)]
        params = [[a], [b], [c], [floor, d], [request]]
        row = Case(f"sensor {i}", [data], [steps, cells, 1, 1, *words], 4 if valid else 1,
                   expected, out, loads + reads, writes=stores + writes, intermediate=recent,
                   handoff=pairs, helper_words=params + ([[]] if valid else []))
        yield row
        if not i:
            yield from word_boundaries(row)
    yield Case("before prices", [[1]*(LIMIT+1)], [MASK]*10, 0)


def check_words(folder, baseline):
    for entry in (TOPK_COUNT, WINDOW, CASCADE):
        built = build(folder, entry, baseline=baseline)
        assert (built.meter.input_limit, built.meter.scratch) == (LIMIT, 8*LIMIT)
        cases = {TOPK_COUNT: topk(built.meter, baseline, entry),
                 WINDOW: windows(built.meter), CASCADE: cascades(built.meter)}
        rows = list(cases[entry])
        caps = check(*built, rows, pending=entry != WINDOW)
        n = len(rows[0].readers[0])
        words = rows[0].args[4:]
        raw = ",".join(map(str, words))
        cap = multi.request_ops(entry, built.file, [n], ("--words", raw))
        check_request_cap(built, [n], cap, ("--words", raw))
        changed = ",".join(map(str, [*words[:-1], words[-1]+1]))
        expect("--request-ops allows", invoke("certify", entry, built.file, "--lengths", n,
                                             "--words", changed, "--request-ops", cap, reject=True))
        print(f"{entry.stem}: n={n} words=[{raw}] ceiling {cap}, any words {caps[(n,)]}")


REWRITES = ("insort_right", "encodeFrom", "frame")
FRAME_LIMITS = {stream.FRAME: 4096, owner.DRIVER / "cases.lorlib": 8}


def rewrite_inputs(path, name):
    n = owner.LIMIT
    if name == "frame":
        limit = FRAME_LIMITS[path]
        # The retry on an eight-word wire reaches the guest ceiling.
        yield [0]*3, [144, 13, 2], 1
        for fuel, cells, tag in [(93, 10, 2), (93, 11, None), (130, 11, 1), (93, 12, 1),
                                 (88, 10, None)]:
            yield [42, 0, 7], [fuel, cells, 2], tag
        yield [42, 0, 7], [130, 11, 1], None
        # Nine words fit only the larger wire cap. At full input length
        # force a retry there, then reuse the instance with shorter inputs.
        yield [0, 0, 0, MASK], [121, 16, 2], 1 if limit >= 9 else 2
        yield [0]*n, [33*n+45, 3*n+4, 2], 1 if limit >= 2*n+2 else 2
        yield [MASK], [52, 7, 2], 1
        yield [], [34, 3, 2], 2
        yield [], [34, 5, 2], 1
    elif name == "insort_right":
        # With key zero the two sorted pairs differ by one exchange.
        yield [1, 2], [50, 7, 2, 0], 1
        yield [0, 1], [44, 7, 2, 0], 1
        yield [1, 2], [44, 7, 2, 0], None
        yield [1, 2], [49, 7, 2, 0], None
        # The refused resize needs just one frame. Granting another cell
        # admits the resize and the previous step grant no longer suffices.
        yield [1, 2], [11, 6, 1, 0], 2
        yield [1, 2], [10, 6, 1, 0], None
        yield [1, 2], [11, 6, 2, 0], 2
        yield [1, 2], [11, 7, 2, 0], None
        yield [1, 2], [50, 7, 1, 0], None
        yield [1, 2], [50, 2, 2, 0], None
        yield [], [24, 2, 2, 0], 1
        yield list(range(1, n+1)), [13*n+24, 3*n+1, 2, 0], 1
        yield [MASK], [25, 4, 2, MASK], 1
    else:
        assert name == "encodeFrom"
        yield [3, 5, 9], [37, 4, 2, 1], 0
        yield [0, MASK, 0], [37, 4, 2, 1], 0
        yield [3, 5, 9], [36, 4, 2, 1], None
        yield [0, MASK, 0], [37, 4, 1, 1], None
        yield [3, 5, 9], [37, 3, 2, 1], None
        yield [], [7, 1, 2, MASK], 0
        yield [], [6, 1, 2, MASK], None
        yield [MASK-i for i in range(n)], [10*n+7, n+1, 2, 1], 0
        yield [MASK], [17, 2, 2, 0], 0


def rewrite_result(path, name, xs, words, expected, line):
    fuel, cells, depth = words[:3]
    if name == "frame":
        data, once = stream.plan(name, xs, [])
        packet = stream.result(name, xs, data, once, FRAME_LIMITS[path], cells)
    else:
        packet = rewrite_model(name, xs, words[3], cells)
        data = packet[:-8]
    assert packet is not None
    funded = all(cost <= grant for cost, grant in zip(packet[-6::2], [fuel, cells, depth], strict=True))
    assert (packet[-8] if funded else None) == expected
    if not funded:
        gate = "staging" if fuel < len(xs)+3 or cells < len(xs)+1 else "call"
        assert line.startswith(f"denied {gate} "), line
        # Data words precede the logical test. The footer stays unwritten.
        return None, data
    tag, *parts = line.split()
    fields = dict(item.split("=") for item in parts)
    s, c, f = map(int, fields["total"].split(","))
    actual = [*json.loads(fields["data"]), ("array", "left", "right").index(tag),
              int(fields["cap"]), s, s-int(fields["work"]), c, c-int(fields["live"]), f, f]
    assert actual == packet, (line, packet)
    if name == "frame":
        packet = stream.publication(xs, packet)
    return packet, packet


def owner_inputs(path, name):
    # Logical steps, cells and frames, then the expected tag. None means
    # that staging or the call itself was unfunded, even with transport.
    if name == "appendSamples":
        direct = path.stem == "direct"
        steps, cells = (18, 7) if direct else (21, 8)
        words = [4, MASK]
        rows = [(steps, cells, 1, 1), (21, 7, 1, 1 if direct else 2), (21, 6, 1, 2),
                (steps-1, cells, 1, None), (steps, 1, 1, None), (steps, cells, 0, None)]
    elif name == "appendPair":
        words = [11, 17]
        rows = [(22, 7, 2, 1), (20, 4, 2, 2), (20, 6, 2, 2), (20, 7, 2, None),
                (19, 4, 2, None), (20, 4, 1, None), (12, 2, 2, 2)]
    else:
        assert name == "preallocate"
        words = []
        rows = [(9, 4, 1, 0), (9, 3, 1, 0), (8, 4, 1, None), (9, 1, 1, None)]
    for s, c, f, expected in rows:
        yield [1], [s, c, f, *words], expected
    if name == "appendSamples":
        yield [1], [MASK, MASK, 1, MASK, 7], 2
    for xs in ([], list(range(owner.LIMIT))):
        yield xs, [MASK, MASK, MASK, *words], rows[0][3]
    # Same guest arguments as the first row. Change both the prefix the
    # host retains and the unrelated one in guest memory.
    yield [MASK], [*rows[0][:3], *words], rows[0][3]


def typed_lines(program, args, lines):
    # The typed evaluator needs the repository's existing Lean objects.
    # The separate Talos process keeps its own runtime search path.
    env = dict(os.environ, LEAN_PATH=str(driver.ROOT / ".lake/build/lib/lean"))
    run = subprocess.run(["lean", "-j1", "--run", program, *args],
                         input="\n".join(lines)+"\n", env=env, text=True, stdout=subprocess.PIPE,
                         timeout=60, check=True)
    return run.stdout.splitlines()


def owner_reference(path, name):
    rows = list(rewrite_inputs(path, name) if name in REWRITES else owner_inputs(path, name))
    lines = [" ".join([name, *multi.wire([xs]), *map(str, words)]) for xs, words, _ in rows]
    replies = typed_lines(owner.DRIVER / "Run.lean", [path], lines)
    for (xs, words, expected), line in zip(rows, replies, strict=True):
        if name in REWRITES:
            packet, scratch = rewrite_result(path, name, xs, words, expected, line)
            yield xs, words, packet, scratch
            continue
        packet = owner.receipt(xs, words, line)
        assert (packet[0] if packet else None) == expected, (name, line)
        if name == "appendPair" and words[:3] == [20, 4, 2]:
            assert packet == [2, 2, 20, 2, 4, 1, 2, 2, 11]
        if name == "preallocate" and words[:3] == [9, 4, 1]:
            assert packet == [0, 2, 9, 1, 4, 1, 1, 1]
        yield xs, words, packet, packet or []


def owner_cases(name, reference, quotes, base):
    tried_empty_credit = False
    rewrite = name in REWRITES
    for i, (xs, words, packet, out) in enumerate(reference):
        grant = quotes[len(xs)]["source"]
        outer = [grant[k] for k in ("steps", "cells", "frames", "calls")]
        reads = list(range(0, 4*len(xs), 4)) if rewrite else []
        writes = stores_at(base, out)
        retained = name == "frame" and packet is not None and packet[-8] == 6
        if retained:
            # The eight-word receipt overwrites the speculative frame.
            # A longer private tail survives without being published.
            candidate = wire(xs)
            writes = stores_at(base, candidate) + writes
            out = packet + candidate[8:]
        reaches = i == 0 or (rewrite and len(xs) == owner.LIMIT and not retained)
        row = Case(f"{name} {i}", [xs], outer + words, 4 if packet else 1, packet, out, reads,
                   writes=writes, reaches_cap=reaches)
        yield row
        if name == "frame":
            if xs == [42, 0, 7] and packet:
                yield from boundaries(row)
                if retained:
                    yield replace(row, name="replenished", args=[*outer[:3], 2, *words])
        elif (i == 0 or (name == "appendPair" and i == 1) or
              (rewrite and packet and (packet[-8] == 2 or not xs))):
            yield from boundaries(row)
        if packet is None:
            # The outer refusal takes precedence over logical failure.
            yield shortfall(row, 0)
            if not tried_empty_credit:
                yield replace(row, name="unfunded without credit", args=[*outer[:3], 0, *words])
                tried_empty_credit = True
    yield Case("over capacity", [[0]*(owner.LIMIT+1)], [MASK]*4 + words, 0)


def check_owners(folder):
    cases = owner.DRIVER / "cases.lorlib"
    for path, name, fixed, rate, width in [
            (owner.LOG / "direct.lorlib", "appendSamples", 132, 0, 12),
            (owner.LOG / "buffered.lorlib", "appendSamples", 144, 0, 12),
            (cases, "preallocate", 79, 0, 8),
            (cases, "appendPair", 182, 0, 10),
            (cases, "insort_right", 156, 21, 9),
            (cases, "encodeFrom", 65, 15, 8),
            (stream.FRAME, "frame", 179, 18, 10),
            (cases, "frame", 179, 18, 10)]:
        rewrite = name in REWRITES
        abi = "rewrite-v2" if name == "frame" else "rewrite-v1" if rewrite else "append-v1"
        cells_per_word = 3 if name == "frame" else 2 if rewrite else 1
        reference = list(owner_reference(path, name))
        lengths = sorted({len(xs) for xs, *_ in reference})
        if not rewrite:
            assert reference[0][1:] == reference[-1][1:]
        options = ("--owner", name, "--upto", owner.LIMIT)
        for baseline in (True, False):
            dest = folder / ("baseline" if baseline else "selected")
            dest.mkdir(exist_ok=True)
            built = build(dest, path, options, baseline)
            m = built.meter
            assert m.pages == 1 and m.caps == [owner.LIMIT] and m.scratch == 4*owner.LIMIT
            assert not m.chain and any(op == "i32.load" for op, _ in m.code) == rewrite
            quotes = {n: owner.quote(path, built.file, options, n) for n in lengths}
            for n, q in quotes.items():
                steps, cells = fixed + rate*n, cells_per_word*n + width
                assert q["ownerABI"] == abi and q["wordCount"] == m.arity - 5
                assert q["source"] == dict(steps=steps, cells=cells, frames=1, calls=1)
                limit = built.bill["ops"]
                if name == "insort_right":
                    limit = 41*n + 340 + int(baseline)
                elif name == "encodeFrom":
                    limit = 35*n + 163 + 2*int(baseline)
                elif name == "frame":
                    limit = 48*n + 350 if baseline else 46*n + 349
                assert q["guest"]["frames"] == 1 and q["guest"]["ops"] == limit
            assert quotes[owner.LIMIT]["guest"]["ops"] == built.bill["ops"]
            samples = list(owner_cases(name, reference, quotes, m.scratch))
            check(*built, samples, owner_quotes=quotes)
            n = len(reference[0][0])
            check_request_cap(built, (n,), quotes[n]["guest"]["ops"], options)


def extend_reference(path, name, bound):
    # Use the independent branch prices and run the typed procedure with
    # both owners. Only src and scalar metadata reach the guest below.
    batch = []
    for row in extend.samples(name, bound):
        line, expected, xs, words = row
        dst = line.split()[0 if bound is None else 3]
        ss, ds = (0, 0) if bound is None else (words[3], words[5])
        primary = dst == "1,2" and xs == [7, 8, 9]
        regular = name == "appendAll" or words[-1] == 8
        standard = (ss, ds) == (bound or 0, 0)
        # Vary fuel, space and depth around both sides of a reservation.
        # Swapping four spare cells keeps occupancy fixed but changes growth.
        if primary and regular and (standard or ((ss, ds) == (0, 4) and words[1] == 11)):
            batch.append(row)
        elif words[1] == MASK and isinstance(expected, list):
            if primary and (standard or (ss, ds) in [(0, 0), (4, 2)]):
                batch.append(row)
            elif standard and (not xs or len(xs) >= 5 or dst in ("-", f"{MASK},0")):
                batch.append(row)
    lines = typed_lines(extend.ORACLE, [path, name], [row[0] for row in batch])
    for (line, expected, xs, words), raw in zip(batch, lines, strict=True):
        actual = json.loads(raw) if raw.startswith("[") else raw
        assert actual == expected, (name, line, expected, actual)
        candidate = xs if name == "appendAll" else [x for x in xs if x >= words[-1]]
        packet = actual if isinstance(actual, list) else None
        if packet:
            assert packet[-8] in (1, 2)
            assert packet[:-8] == (candidate if packet[-8] == 1 else [])
        yield line, xs, words, candidate, packet


def extension(row, base, candidate, packet):
    # A right arm rolls back the logical count and overwrites the start
    # of the candidate. Its physical tail can survive past the footer.
    reads = list(range(0, 4*len(row.readers[0]), 4))
    writes = stores_at(base, candidate)
    if packet:
        writes += stores_at(base + 4*(len(packet)-8), packet[-8:])
    scratch = packet + candidate[len(packet):] if packet else candidate
    return replace(row, reads=reads, writes=writes, scratch=scratch)


def extend_cases(reference, quotes, base):
    varied = set()
    for line, xs, words, candidate, packet in reference:
        price = quotes[len(xs)]["source"]
        outer = [price[k] for k in ("steps", "cells", "frames", "calls")]
        tag = packet[-8] if packet else None
        row = Case(line, [xs], outer + words, 4 if packet else 1, packet,
                   reaches_cap=tag == 1 and candidate == xs and packet[-3] > 0)
        row = extension(row, base, candidate, packet)
        yield row
        if len(xs) == 3 and tag not in varied:
            varied.add(tag)
            if packet:
                yield from boundaries(row)
            else:
                yield shortfall(row, 0)
                yield replace(row, name="no logical result or credit", args=[*outer[:3], 0, *words])
    assert varied == {1, 2, None}
    yield Case("over source capacity", [[0]*(extend.LIMIT+1)], [MASK]*4 + words, 0)


def extend_handles(path, name, builds):
    # Chain two of the selected guest packets through the public owner
    # loader. Only the loader knows the destination words.
    src = [7, 8, 9]
    scalar = [] if name == "appendAll" else [8]
    cases = []
    for (file, samples), meta, tag in zip(builds, ([2], [0, 2, 0]), (2, 1), strict=True):
        s = next(r for r in samples if r.status == 4 and r.readers == [src]
                 and r.args[7:] == meta + scalar and r.sent[-8] == tag)
        cases.append([str(file), s.args[4:7] + scalar, s.sent])
    program = """
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {dense, loadOwner} from './tools/owner.mjs'
const [name, path, upto, src, cases] = JSON.parse(readFileSync(0, 'utf8'))
const [[, first, right], [, next, left]] = cases
const [start, resume] = cases.map(([file], i) => loadOwner(readFileSync(file), path,
  {name, upto, length: src.length, resume: i ? 4 : undefined}))
for (const dst of [[1, 2], [0xffffffff, 0]]) {
  const pair = [dense(dst), dense(src)]
  const declined = start(pair, first, start.quote.source, () => false)
  assert.deepEqual([declined.status, declined.sent, ...pair.map(h => h.read())], [3, right, dst, src])
  const kept = start(pair, first)
  assert.deepEqual([kept.status, kept.sent, kept.owner.read(), kept.source.read()], [4, right, dst, src])
  const done = resume([kept.owner, kept.source], next)
  assert.deepEqual([done.status, done.sent, done.owner.read(), done.source.read()],
                   [4, left, [...dst, ...left.slice(0, -8)], src])
  assert.deepEqual([done.owner.capacity, done.source.capacity], [left.at(-7), src.length])
}
"""
    subprocess.run([NODE, "--input-type=module", "-e", program], timeout=30, check=True,
                   env=dict(os.environ, LORENZ=str(driver.CLI)), text=True,
                   input=json.dumps([name, str(path), extend.LIMIT, src, cases]))


def check_extend(folder):
    for name, path, rate, fixed, slope, fresh, resumed in [
            ("appendAll", extend.APPEND, 3, 170, 23, (374, 362), (455, 445)),
            ("filterAppend", extend.EXTEND, 15, 174, 35, (378, 375), (459, 458))]:
        selected = []
        for bound in (None, 4):
            resume = bound is not None
            ref_ops, selected_ops = resumed if resume else fresh
            reference = list(extend_reference(path, name, bound))
            lengths = sorted({len(xs) for _, xs, *_ in reference})
            options = ("--owner", name, "--upto", extend.LIMIT)
            if resume:
                options += ("--resume", bound)
            for baseline in (True, False):
                mode = "reference" if baseline else "selected"
                print(f"{name} {mode}, " + (f"resume {bound}" if resume else "fresh"))
                dest = folder / f"{mode}-{bound}"
                dest.mkdir(exist_ok=True)
                built = build(dest, path, options, baseline)
                m = built.meter
                assert m.pages == 1 and m.caps == [extend.LIMIT] and m.scratch == 4*extend.LIMIT
                quotes = {n: owner.quote(path, built.file, options, n) for n in lengths}
                for n, q in quotes.items():
                    steps = fixed + rate*n + 26*resume
                    assert q["ownerABI"] == "extend-v1" and q["ownerLimit"] == extend.LIMIT
                    assert q.get("ownerMaxSpare") == bound
                    assert q["wordCount"] == m.arity - 5 == 4 + 2*resume + (name == "filterAppend")
                    assert q["source"] == dict(steps=steps, cells=2*n+8, frames=1, calls=1)
                    assert q["guest"]["ops"] == (ref_ops if baseline else selected_ops) + slope*n
                assert quotes[extend.LIMIT]["guest"]["ops"] == built.bill["ops"]
                samples = list(extend_cases(reference, quotes, m.scratch))
                samples.sort(key=lambda s: not (s.reaches_cap and s.status == 4 and len(s.readers[0]) == 3))
                check(*built, samples, owner_quotes=quotes)
                check_request_cap(built, (3,), quotes[3]["guest"]["ops"], options)
                if not baseline:
                    selected.append((built.file, samples))
        extend_handles(path, name, selected)


def path_cases(meter):
    for i, (data, suffix) in enumerate([
            (b"drop.txt\0\xff.csv\0a\nb.csv\0", CSV), (b"\xff"*4 + b"\0", MASK),
            (b"csv\0", int.from_bytes(b"\0csv", "big")), (b"", CSV), (b".csv\0\0", CSV),
            (b"ok.csv\0unfinished", CSV), (b"\x80.txt\0", CSV)]):
        n = len(data)
        out = filter_paths(data, suffix)
        # Each name is tentatively written. Only a match moves the next
        # write past this name, even if a later malformed record fails.
        writes = []
        start = kept = 0
        for j, byte in enumerate(data):
            writes.append((meter.scratch + kept + j-start, byte))
            if not byte:
                if filter_paths(data[start:j+1], suffix):
                    kept += j+1-start
                start = j+1
        row = Case(f"path {i}", [list(data)], [25*n+17, 2*n, 1, 1, suffix],
                   1 if out is None else 4, None if out is None else list(out),
                   reads=list(range(n)), writes=writes)
        yield row
        if not i:
            yield from boundaries(row)
    n = meter.input_limit
    yield Case("full but short", [[0]*n], [25*n+16, 2*n, 1, 1, CSV], 0)
    yield Case("over capacity", [[0]*(n+1)], [MASK]*4 + [CSV], 0)


def check_bytes(folder, baseline):
    flags = ("--packed", "--pages", 1)
    built = build(folder, multi.EX / "paths32.lor", flags, baseline)
    m = built.meter
    assert m.pages == 1 and m.caps == [32768] and m.scratch == 32768
    expect("Calls needs 1", invoke("certify", built.source, built.file, *flags,
                                   "--allow", "Calls=0", reject=True))
    invoke("certify", built.source, built.file, reject=True)  # ordinary word layout
    rows = list(path_cases(m))
    caps = check(*built, rows)
    first = (len(rows[0].readers[0]),)
    check_request_cap(built, first, caps[first], flags)

    # Unequal capacities reach the last byte of a page with only two visits.
    lib = "interleave.lorlib"
    (folder / lib).write_bytes((PAIRS.parent / lib).read_bytes())
    source = folder / "byte-pairs.lor"
    source.write_text(PAIRS.read_text().replace("upto 4096", "upto (65530,2)"))
    built = build(folder, source, flags, baseline)
    m = built.meter
    assert m.pages == 1 and m.offsets == [0, 65530] and m.scratch == 65532
    out = [0, 255, 254, 3]
    pair = Case("page end", [[0, 254, 1], [255, 3]], [19, 9, 1, 1], 4, out, out,
                [0, 65530, 1, 65531], writes=list(enumerate(out, 65532)), reaches_cap=True)
    over = Case("right over capacity", [[1], [2, 3, 4]], [MASK]*4, 0)
    check(*built, [pair, *boundaries(pair), over])


def decode_cases(base):
    # Supply canonical groups independently of the decoder. An invalid
    # terminal costs 24 steps, stops the scan and keeps the prefix private.
    edges = [x for k in (7, 14, 21, 28) for x in (2**k-1, 2**k)]
    for i, (words, suffix, stop) in enumerate([
            ([0, 1, 624485, MASK], [], 0), (edges+[1 << 31], [], 0), ([127, 0], [], 0), ([], [], 0),
            ([624485], [128], 1), ([256], [128, 0, 7], 2),
            ([MASK], [255]*4+[16, 1], 5), ([], [128]*5+[1], 5)]):
        prefix = leb128(words)
        data = prefix + suffix
        # A continuation costs 37, a completed word's final byte 39.
        read = len(prefix) + stop
        work = 11 + 37*read + 2*len(words) - 13*(stop < len(suffix))
        n = len(data)
        row = Case(f"decode {i}", [data], [42*n+13, 2*n, 1, 1], 1 if stop else 4,
                   None if stop else words, words, list(range(read)),
                   writes=stores_at(base, words), work=work, reaches_cap=n == len(words))
        yield row
        if not i:
            yield from boundaries(row)


def bin_cases(base):
    for i, keys in enumerate(([255]*256 + [0, 128, 255], [], [1, 2, 1, 0])):
        bins = [0]*256
        reads, writes = [], stores_at(base, bins)
        for j, key in enumerate(keys):
            offset = base + 4*key
            reads.extend([j, offset])
            bins[key] += 1
            writes.append((offset, bins[key]))
        n = len(keys)
        row = Case(f"byte histogram {i}", [keys], [12*n+778, n+256, 1, 1], 4, bins, bins,
                   reads, writes=writes, work=11*n+776, reaches_cap=True)
        yield row
        if not i:
            yield from boundaries(row)


def check_byte_input(folder, baseline):
    flags = ("--byte-input", "--pages", 1)
    for name, n, cases, steps in [("unvarint", 13104, decode_cases, 42*13104+13),
                                  ("byte-histogram", 64512, bin_cases, 12*64512+778)]:
        built = build(folder, multi.EX / (name + ".lor"), flags, baseline)
        m = built.meter
        assert m.pages == 1 and m.caps == [n] and m.scratch == n
        for mode in [(), ("--packed",)]:
            invoke("certify", built.source, built.file, *mode, reject=True)
        rows = list(cases(m.scratch))
        rows.extend([Case("full but short", [[0]*n], [steps-1, MASK, 1, 1], 0),
                     Case("over capacity", [[0]*(n+1)], [MASK]*4, 0)])
        caps = check(*built, rows, pending=cases is bin_cases)
        first = (len(rows[0].readers[0]),)
        check_request_cap(built, first, caps[first], flags)
        print(f"{name}: {first[0]} bytes, request ceiling {caps[first]}")

    # The second reader begins unaligned. Three padding bytes then
    # separate it from the last four words of the page.
    lib = "interleave.lorlib"
    (folder / lib).write_bytes((PAIRS.parent / lib).read_bytes())
    source = folder / "aligned-pairs.lor"
    source.write_text(PAIRS.read_text().replace("upto 4096", "upto (65515,2)")
                      .replace("publish with", "publish to local else mirror with"))
    built = build(folder, source, flags, baseline)
    m = built.meter
    assert m.pages == 1 and m.offsets == [0, 65515] and m.scratch == 65520
    assert m.ports == ["local", "mirror"]
    out = [0, 255, 254, 3]
    pair = Case("last word", [[0, 254, 1], [255, 3]], [21, 9, 1, 2], 4, out, out,
                [0, 65515, 1, 65516], writes=stores_at(m.scratch, out), work=17)
    route = {"local": False, "mirror": True}
    empty = Case("stale words", [[254], []], [9, 1, 1, 2], 4, [], [], [], route=route, work=5)
    over = Case("right over capacity", [[1], [2, 3, 4]], [MASK]*4, 0, route=route)
    rows = [replace(r, reaches_cap=len(r.attempts) == 2) for r in offers(pair, m.ports)]
    check(*built, [*rows, empty, over])


LIMITS = dict(name="limits", stride=3, key=0, slot=2, limit=256)
PRICES = dict(name="prices", stride=2, key=1, slot=0, limit=2)


def lookup_price(source, n, words, libraries=()):
    # Credits and source steps both follow the number of complete
    # records in the handoff. The window has a second delivery port.
    slots = "allowance-slots.lorlib" in libraries
    if source == ALLOWANCE and (slots or "allowance-rows.lorlib" in libraries):
        r = n // 2
        steps, cells, rows, ports = 32*r*r + (93 if slots else 80)*r + 36, n + 6*r, min(256, r), 1
    elif source == ALLOWANCE:
        fast = "allowance-fast.lorlib" in libraries
        steps, cells, rows, ports = (13 if fast else 21)*n*n + 48*n + 40, 5*n, min(256, 2*n//3), 1
    else:
        steps, cells, m = handoff_price(WINDOW, n, words[1])
        rows, ports = min(2, m//2), 2
    return dict(steps=steps + 1 + 4*rows + 2*(ports-1), cells=cells,
                frames=1, calls=rows + ports)


def lookup_case(source, xs, words, table, credits, route, *, libraries=()):
    # Compute the producer's report with ordinary arithmetic. The group
    # totals fit a word on success, but even invalid scratch is observed.
    n = len(xs)
    if source == ALLOWANCE:
        spec = LIMITS
        sums = {}
        for k, amount in zip(xs[::2], xs[1::2]):
            sums[k] = sums.get(k, 0) + amount
        valid = n % 2 == 0 and all(xs[1::2]) and sum(sums.values()) == words[0]
        rows = [x for k, total in sums.items() for x in (k, total & MASK, 0)]
        if n % 2 and xs[-1] not in sums:
            rows.append(xs[-1])
    else:
        spec = PRICES
        start, count = words
        valid = count <= 512 and start + count <= n
        rows = xs[start:start+count] if valid else []
    price = lookup_price(source, n, words, libraries)
    args = [price["steps"], price["cells"], 1, credits, *words]
    case = Case(f"{xs}, {words}, {table}, credits {credits}, {route}", [xs], args, 1, scratch=[], intermediate=rows,
                handoff=[int(valid), len(rows)], route=route, table=table)
    stride = spec["stride"]
    if not valid or len(rows) % stride or len(rows) > stride * spec["limit"]:
        return case
    for i in range(0, len(rows), stride):
        if len(case.queries) == credits:
            return replace(case, status=2)
        key = rows[i + spec["key"]]
        value = table.get(key)
        case.queries += ((key, value),)
        if value is None:
            return replace(case, status=5)
        rows[i + spec["slot"]] = value
    if source == ALLOWANCE:
        for k, amount, cap in zip(rows[::3], rows[1::3], rows[2::3], strict=True):
            case.scratch.extend([k, amount])
            if cap < amount:
                valid = False
            else:
                case.scratch.append(cap - amount)
    else:
        case.scratch = list(dict.fromkeys(rows))
    if valid:
        remaining = credits - len(case.queries)
        case.status, attempts = decision(case.scratch, route, case.ack, remaining, True)
        if attempts:
            case.sent = case.scratch
    return case


def check_lookup(folder, baseline):
    def short(row):
        return [replace(shortfall(row, i), table=row.table, route=row.route) for i in range(3)]

    batch = [501, 2500, 733, 1200, 501, 700]
    limits = {733: 1200, 501: 3500}  # opposite to the producer's row order

    def payment(xs=batch, total=4400, table=limits, calls=3, accept=True):
        return lookup_case(ALLOWANCE, xs, [total], table, calls, {"publish": accept})

    built = build(folder, ALLOWANCE, baseline=baseline)
    assert built.meter.lookup == LIMITS and built.meter.pages == 1
    good = payment()
    assert good.sent == [501, 3200, 300, 733, 1200, 0]
    full = [0, 1]*256
    cap = lookup_price(ALLOWANCE, 512, [256])
    cases = [
        good, *short(good), *(payment(calls=k) for k in (0, 1, 2, 5, MASK)), payment(accept=False),
        payment(table={}), payment(table={501: 3500}), payment(table={501: 0, 733: 1200}),
        payment(table={501: 3500}, calls=2), payment(table={501: 0, 733: 1200}, calls=2),
        payment(table={501: 3199, 733: 1200}), payment(table={501: 0}),
        payment(total=4399), payment([5, 0], 0), payment([7, 2, 9], 2),
        payment([0, MASK, 0, 1], 0), payment([MASK, MASK], MASK, {MASK: MASK}),
        payment([0, 1, 1 << 31, 2], 3, {0: MASK, 1 << 31: 1 << 31}),
        payment([], 0, {}), payment([], 0, {}, 0),
        Case("full, short steps", [full], [cap["steps"]-1, 2560, 1, 257, 256], 0, table=limits),
        Case("overlong", [full+[0]], [MASK]*5, 0, table=limits)]
    caps = check(*built, cases)
    check_request_cap(built, (6,), caps[6,], ("--words", "4400"))

    # A different field order, a word-capped producer, and named fallback.
    src = folder / "priced-window.lor"
    src.write_text(WINDOW.read_text().replace("then distinct publish with",
        "lookup prices stride 2 key 1 into 0 upto 2\n  then distinct publish to primary else backup with"))
    built = build(folder, src, baseline=baseline)
    assert built.meter.lookup == PRICES and built.meter.pages == 1
    data = [7, 501, 3, 733, 1, 501]
    prices = {501: 0, 733: MASK}

    def window(count=4, calls=4, start=0, table=prices, first=False, second=True, xs=data):
        return lookup_case(src, xs, [start, count], table, calls, {"primary": first, "backup": second})

    good = window()
    assert good.sent == [0, 501, MASK, 733]
    cases = [
        good, *short(good), *(window(calls=k) for k in (0, 1, 2, 3, 5)),
        window(first=True), window(second=False), window(table={501: 0}), window(start=2),
        window(xs=[1, 501, 2, 501]), *(window(count=n) for n in (0, 2, 3, 6, 7)),
        window(0, 0), window(3, 0), window(2, 1, table={}), window(1, start=MASK)]
    caps = check(*built, cases)
    # Holding reader length fixed, two requested words fund only one lookup.
    flags = ("--lengths", 6, "--words", "0,2")
    q = json.loads(invoke("certify", src, built.file, *flags, "--quote-json", "--allow", "Calls=4"))
    assert q["guest"]["ops"] < caps[6,] and q["source"]["calls"] == 3
    # Deployment still covers both records and both publication ports.
    expect("Calls needs 4", invoke("certify", src, built.file, *flags, "--allow", "Calls=3", reject=True))
    check_request_cap(built, (6,), q["guest"]["ops"], ("--words", "0,2"))

    # Replace the key itself. The last helper reuses the producer's
    # buffer, routes a second reader and receives only the leftover grant.
    src = folder / "lookup-through.lor"
    src.write_text("""stream collect(mut array dst, array raw) returns word steps infer {
  for x in raw { emit dst x; }
  return 1;
}
stream appendTag(mut array dst, array ids, array footer) returns word steps infer {
  for x in ids { emit dst x; }
  for y in footer { emit dst y; }
  return 1;
}
plugin collect upto (16,2) lookup prices stride 1 key 0 into 0 upto 3
  then collect then appendTag publish to primary else backup with quota(Calls);
""")
    built = build(folder, src, baseline=baseline)
    assert built.meter.lookup == dict(name="prices", stride=1, key=0, slot=0, limit=3)
    q = json.loads(invoke("certify", src, built.file, "--lengths", "3,1", "--quote-json"))
    assert q["source"] == dict(steps=69, cells=13, frames=1, calls=5)
    keys, values = [0, MASK, 0], [MASK, 0, MASK]
    out = values + [7]
    route = {"primary": False, "backup": True}
    through = Case("same slot", [keys, [7]], [69, 13, 1, 5], 4, out, out, reaches_cap=True,
                   intermediate=values, handoff=[1, 3, 1, 3], route=route, table={0: MASK, MASK: 0},
                   queries=tuple(zip(keys, values, strict=True)))
    partial = replace(through, name="mid-query", args=[69, 13, 1, 2], status=2, sent=None, scratch=[],
                      intermediate=[MASK, 0, 0], handoff=[1, 3], reaches_cap=False, queries=through.queries[:2])
    check(*built, [through, partial,
                   replace(partial, name="missing", status=5, table={0: MASK},
                           intermediate=[MASK, MASK, 0], queries=((0, MASK), (MASK, None))),
                   replace(through, name="mid-publication", args=[69, 13, 1, 4], status=2, reaches_cap=False)])


def offers(row, ports):
    # Accept at each possible position or refuse all. Test one spare
    # credit as well as every way of exhausting the route early.
    n = len(ports)
    for first in range(n+1):
        route = {name: i >= first for i, name in enumerate(ports)}
        for calls in range(n+2):
            args = [*row.args[:3], calls, *row.args[4:]]
            status = 4 if first < min(n, calls) else 2 if calls < n else 3
            yield replace(row, name=f"accept {first}, credits {calls}", args=args, route=route,
                          status=status, sent=row.sent if calls else None)
    for i in range(3):
        yield replace(shortfall(row, i), route=dict.fromkeys(ports, False))


def check_ports(folder, baseline):
    # Two imports move the wrapper to function 2 and its private pass to 3.
    built = build(folder, FALLBACK, baseline=baseline)
    m = built.meter
    assert m.ports == ["primary", "backup"] and m.chain and m.pages == 1
    xs, out, base = [24, 104, 17, 99], [0, 1, 3], m.scratch
    writes = stores_at(base, [0]*3) + [(base+4, 1), (base+8, 3)]
    row = Case("alarm", [xs], [3992, 8, 1, 2, 80, 4], 4, out, out,
               [0, 4, 8, 12, 0, 4, base+4, 8, 12, base+8], writes=writes, helper_words=[[80, 4]])
    bad = Case("invalid slots", [xs], [3992, 5, 1, 2, 80, 1], 1, scratch=[1],
               reads=[0, 4, 8, 12], route={"primary": False, "backup": True})
    caps = check(*built, [*offers(row, m.ports), bad], pending=True)
    check_request_cap(built, (4,), caps[4,], ("--words", "80,4"))

    # Three imports in a direct byte plugin. An attempted empty offer
    # still consumes one credit at each reached port.
    src = folder / "fallback-frame.lor"
    lib = "decode-frame.lorlib"
    (folder / lib).write_bytes((ENTRY.parent / lib).read_bytes())
    src.write_text(ENTRY.read_text().replace("publish with", "publish to local else mirror else archive with"))
    built = build(folder, src, ("--packed", "--pages", 1), baseline)
    ports = ["local", "mirror", "archive"]
    assert built.meter.ports == ports and built.meter.pages == 1
    out = [42, 0, 255]
    row = Case("frame", [wire(out)], [63, 12, 1, 3], 4, out, out, list(range(6)), stores=3)
    route = dict(zip(ports, [False, True, True], strict=True))
    extra = [Case("empty", [[0, 1]], [31, 4, 1, 1], 2, [], [], route=route),
             Case("empty", [[0, 1]], [31, 4, 1, 2], 4, [], [], route=route),
             Case("bad escape", [[0, 2]], [31, 4, 1, 3], 1, route=route)]
    check(*built, [*offers(row, ports), *extra])


def slot_access(sample, meter):
    """Predict the running totals, in-place lookup and consumer, including rejected prefixes."""
    assert meter.lookup == LIMITS and meter.offsets == [0] and meter.output_size == 4
    if not sample.status:
        return replace(sample, reads=[], writes=[], intermediate=[], handoff=[], scratch=[])
    xs, = sample.readers
    credits, left = sample.args[3:]
    base = meter.buffers[0][0]
    reads, writes, rows, queries, out = [], [], [], [], []

    def emit(dst, start, *words):
        for word in words:
            writes.append((start + 4*len(dst), word))
            dst.append(word)

    valid = len(xs) % 2 == 0
    if valid:
        keys, amounts = xs[::2], xs[1::2]
        for i, (key, x) in enumerate(zip(keys, amounts, strict=True)):
            reads.extend((8*i, 8*i + 4))
            if not x or x > left:
                valid = False
                break
            left -= x
            # Only totals in triples already emitted on this call may be read.
            cached = rows[:6:3]
            if key in cached:
                slot = cached.index(key)*3 + 1
                reads.append(base + 4*slot)
                rows[slot] += x
                writes.append((base + 4*slot, rows[slot]))
                continue
            if len(rows) >= 6:
                # The fallback reads through the earliest prior match or
                # the entire batch, including any later invalid payments.
                first = keys.index(key)
                reads.extend(range(0, 8*(first+1 if first < i else len(keys)), 4))
                if first < i:
                    continue
                x = sum(y for k, y in zip(keys, amounts) if k == key) & MASK
            emit(rows, base, key, x, 0)

    valid = valid and not left
    if valid:
        for j in range(0, len(rows), 3):
            if len(queries) == credits:
                break
            reads.append(base + 4*j)
            value = sample.table.get(rows[j])
            queries.append((rows[j], value))
            if value is None:
                break
            rows[j+2] = value
            writes.append((base + 4*(j+2), value))
        else:
            for j in range(0, len(rows), 3):
                reads.extend(range(base + 4*j, base + 4*j + 12, 4))
                key, total, limit = rows[j:j+3]
                if total > limit:
                    break
                emit(out, meter.scratch, key, total, limit-total)
    assert queries == list(sample.queries), sample.name
    if sample.scratch is not None:
        assert (rows, out) == (sample.intermediate, sample.scratch), sample.name
    return replace(sample, reads=reads, writes=writes, intermediate=rows,
                   handoff=[int(valid), len(rows)], scratch=out)


def check_slots(built, samples):
    # The worker's fixed wire vector repeats only its first payee.
    # Also hit slot two, revisit an uncached key, then reuse the same
    # instance for a shorter batch with the previous second payee first.
    def probe(xs):
        control = sum(xs[1::2])
        table = dict.fromkeys(xs[::2], MASK)
        return lookup_case(ALLOWANCE, xs, [control], table, len(table)+1, {"publish": True},
                           libraries={"allowance-slots.lorlib"})

    extra = [probe([0, 2, MASK, 3, MASK, 4, 0, 5, 7, 6, 7, 7]), probe([MASK, 1, MASK, 8])]
    visits = []
    check(*built, [slot_access(s, built.meter) for s in samples + extra], pending=True,
          observations=visits)
    return visits[:len(samples)]


def batch_case(row, i, xs, credits, base):
    """Use the observed upstream result as input. The oracle supplies expectations."""
    stage = row["receipt"]["stages"][i]
    grant = stage["grant"]
    assert credits == grant["calls"] and len(xs) == stage["length"]
    args = [grant["steps"], grant["cells"], grant["frames"], credits]
    sample = Case(row["label"], [xs], args, stage["status"], row["packets"][i])
    if stage["name"] == "allowance":
        args.append(row["control"])
        sample.table = dict(row["limits"])
        sample.queries = tuple((q["key"], q["value"]) for q in row["receipt"]["queries"])
    elif stage["name"] == "append":
        # The host retains the destination. Only its length and the
        # three logical grants accompany the live source words.
        args.extend([*row["owner"], row["destination"]])
        if sample.status:
            sample = extension(sample, base, xs, row.get("draft"))
    return sample


def batch_audit(session):
    """Reconstruct the external offers and each compacted prefix from guest packets."""
    audit = session["prefix"].copy()
    for row in session["rows"]:
        visits, receipt = row["visits"], row["receipt"]
        assert len(visits) == len(receipt["stages"]) and len(audit) == row["destination"]
        spent = sum(len(v.queries) + len(v.attempts) for v in visits)
        assert (spent, row["calls"] - spent) == (receipt["spent"], receipt["remaining"])
        offers = []
        if len(visits) == 3 and (packet := visits[-1].result.sent) is not None:
            assert len(packet) >= 8 and packet[-8] in (1, 2)
            if packet[-8] == 1:
                offers.append(packet[:-8])
            accepted = bool(offers) and row["accept"]
            assert visits[-1].attempts == [("publish", accepted)]
            if accepted:
                audit.extend(offers[0])
        assert offers == row["offers"] and audit == row["audit"], row["label"]
        assert len(audit) == receipt["compactedCapacity"]


def check_batch(folder, provider="original"):
    """Run one worker corpus in stage order, batching the interpreter starts."""
    script = driver.ROOT / "experiments/review/batch/check.mjs"
    options = [] if provider == "original" else ["--" + provider]
    capture = json.loads(subprocess.check_output([NODE, script, "--replay", *options], timeout=60,
                         env=dict(os.environ, LORENZ=str(driver.CLI))))
    active, rows = [], []
    for session in capture["sessions"]:
        prefix = session["prefix"]
        for row in session["rows"]:
            # Check this dependency again in order once the append packets arrive.
            row["destination"], row["visits"] = len(prefix), []
            prefix = row["audit"]
            rows.append(row)
            if len(row["bytes"]) <= 13104:
                active.append((row, row["bytes"], row["calls"]))

    for i, name in enumerate(("decode", "allowance", "append")):
        image = capture["images"][name]
        file = folder / f"batch-{name}.wasm"
        file.write_bytes(b64decode(image["bytes"], validate=True))
        flags = tuple(driver.ROOT / flag if flag.endswith(".lorlib") else flag for flag in image["flags"])
        b = certified(file, driver.ROOT / image["source"], flags)
        lengths = {len(xs) for _, xs, _ in active}
        quotes = {n: json.loads(invoke("certify", b.source, file, *b.extra, "--lengths", n,
                                       "--quote-json")) for n in lengths}
        if name == "append":
            assert all(q["ownerABI"] == "extend-v1" and q["ownerLimit"] == 4096 for q in quotes.values())
        samples = [batch_case(row, i, xs, credits, b.meter.scratch) for row, xs, credits in active]
        if name == "allowance" and provider == "slots":
            visits = check_slots(b, samples)
        else:
            visits = []
            check(*b, samples, observations=visits, owner_quotes=quotes if name == "append" else None)
        onward = []
        for (row, xs, credits), visit in zip(active, visits, strict=True):
            row["visits"].append(visit)
            stage = row["receipt"]["stages"][i]
            assert stage["name"] == name
            assert all(stage[k] == quotes[len(xs)][k] for k in ("source", "guest"))
            used = len(visit.queries) + len(visit.attempts)
            assert (used, credits-used) == (stage["spent"], stage["remaining"])
            assert visit.result.ops <= stage["reservedOps"]
            if visit.result.status == 4 and name != "append":
                payload = visit.result.sent
                limit = 512 if name == "decode" else 4096-row["destination"]
                if len(payload) <= limit:
                    onward.append((row, payload, credits-used))
                else:
                    assert row["receipt"]["reason"] == "overflow"
        active = onward
    for session in capture["sessions"]:
        batch_audit(session)
    name = "batch" if provider == "original" else "batch-" + provider
    print(f"{name}: first request ops / ceiling", ", ".join(
        f"{s['name']} {v.result.ops}/{s['reservedOps']}"
        for v, s in zip(rows[0]["visits"], rows[0]["receipt"]["stages"], strict=True)))
    print(f"{name}: {len(rows)} requests, {sum(len(r['visits']) for r in rows)} stage calls agreed")


def check_builds(folder, baseline):
    for entry in (ENTRY, multi.PAYOUT, multi.LENGTHS):
        swap = SWAP if entry == ENTRY else multi.SWAP
        builds = [build(folder, entry, extra, baseline) for extra in ((), swap)]
        assert builds[0].file.read_bytes() != builds[1].file.read_bytes()
        for replacement, built in enumerate(builds):
            samples = frames() if entry == ENTRY else payouts(entry, replacement)
            check(*built, list(samples))
    check_chains(folder, baseline)
    check_pipelines(folder, baseline)
    check_frequencies(folder, baseline)
    check_alarms(folder, baseline)
    check_words(folder, baseline)
    check_direct_count(folder, baseline)
    for source in (RANGES, COMPACT, TELEMETRY):
        check_ranges(folder, baseline, source)
    check_packed_route(folder, baseline)
    for entry, limit, params in ((DELTA, 5461, [0, 0]), (TOPK, 4096, [1])):
        built = build(folder, entry, baseline=baseline)
        meter = built.meter
        assert meter.chain and (meter.pages, meter.readers, meter.input_limit) == (1, 1, limit)
        assert meter.scratch == 8*limit
        rows = list(deltas() if entry == DELTA else topk(meter, baseline))
        rows.append(Case("over capacity", [[7]*(limit+1)], [MASK, MASK, 1, 1, *params], 0))
        check(*built, rows, pending=entry == TOPK)
    for entry in (INTERLEAVE, PAIRS, MERGE):
        check(*build(folder, entry, baseline=baseline), list(walks(entry)))
    guard = folder / "guarded.lor"
    guard.write_text(update.GUARDED)
    for entry, cases in ((update.HIST, histograms), (guard, guarded)):
        built = build(folder, entry, baseline=baseline)
        check(*built, list(cases(built.meter)), pending=True)
    gathered = build(folder, GATHER_FRAME, baseline=baseline)
    check(*gathered, list(gather_frames(gathered.meter)))
    follow = folder / "follow.lor"
    follow.write_text(lookup.FOLLOW)
    for entry, cases in ((lookup.GATHER, lookup.gather), (follow, lookup.follow)):
        built = build(folder, entry, baseline=baseline)
        check(*built, list(indexed(entry, cases(), built.meter)))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable Python assertions to check observations")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lorenz", type=Path, default=driver.ROOT / ".lake/build/bin/lorenz")
    subset = parser.add_mutually_exclusive_group()
    subset.add_argument("--owners-only", action="store_true", help="only replay single-owner procedures")
    subset.add_argument("--extend-only", action="store_true", help="only replay two-owner extensions")
    subset.add_argument("--packed-only", action="store_true", help="only replay single-port packed byte plugins")
    subset.add_argument("--byte-input-only", action="store_true", help="only replay byte readers with word output")
    subset.add_argument("--ports-only", action="store_true", help="only replay named routes without lookup")
    subset.add_argument("--lookup-only", action="store_true", help="only replay typed lookup handoffs")
    subset.add_argument("--batch-only", action="store_true", help="only replay the three-stage batch worker")
    args = parser.parse_args()
    driver.CLI = args.lorenz.resolve()
    full = not (args.lookup_only or args.packed_only or args.byte_input_only or args.ports_only or
                args.owners_only or args.extend_only or args.batch_only)
    if full or args.batch_only:
        with TemporaryDirectory() as folder:
            check_batch(Path(folder))
            check_batch(Path(folder), "fast")
            check_batch(Path(folder), "rows")
            check_batch(Path(folder), "slots")
    if full or args.owners_only:
        print("compiled owners, baseline and selected")
        with TemporaryDirectory() as folder:
            check_owners(Path(folder))
    if full or args.extend_only:
        with TemporaryDirectory() as folder:
            check_extend(Path(folder))
    if args.owners_only or args.extend_only or args.batch_only:
        sys.exit(0)
    for baseline in (True, False):
        print("baseline" if baseline else "selected")
        with TemporaryDirectory() as folder:
            if full or args.packed_only:
                check_bytes(Path(folder), baseline)
            if full or args.byte_input_only:
                check_byte_input(Path(folder), baseline)
            if full or args.ports_only:
                check_ports(Path(folder), baseline)
            if full or args.lookup_only:
                check_lookup(Path(folder), baseline)
            if full:
                check_builds(Path(folder), baseline)
    if not full:
        sys.exit(0)
    print("baseline and fused unpack, default and compact varint")
    with TemporaryDirectory() as folder:
        check_repeats(Path(folder))
