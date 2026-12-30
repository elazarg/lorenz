"""Compare record filters with byte-oriented references, including late failures."""

from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import re
import struct

from plugin_csv import check_sent
from plugin_meter import Module
from plugins import EX, NODE, WABT, engine, expect, invoke, report

LIMIT = 8192
CSV = int.from_bytes(b".csv", "big")
MARKER = struct.Struct("<i")


def paths(data, suffix):
    if any(x > 255 for x in data):
        return None
    names = bytes(data).split(b"\0")
    if names.pop() or b"" in names:
        return None
    tail = suffix.to_bytes(4, "big")
    return b"".join(name + b"\0" for name in names if name.endswith(tail))


def record(samples):
    marker = MARKER.pack(len(samples))
    return marker + samples + marker


def bursts(data, threshold, background):
    if threshold > 255 or background > 255 or any(x > 255 for x in data):
        return None
    raw, output, i = bytes(data), bytearray(), 0
    while i < len(raw):
        if len(raw) - i < 8:
            return None
        size, = MARKER.unpack_from(raw, i)
        end = i + 4 + size
        if size < 0 or end + 4 > len(raw) or MARKER.unpack_from(raw, end) != (size,):
            return None
        samples = raw[i + 4:end]
        if max(samples, default=-1) >= threshold:
            output.extend(record(bytes(max(0, x - background) for x in samples)))
        i = end + 4
    return bytes(output)


def fixtures(oracle, args):
    if oracle is paths:
        good = b"dir/a\nb.csv\0\xff.txt\0.csv\0"
        assert paths(good, CSV) == b"dir/a\nb.csv\0.csv\0"
        yield good, (int.from_bytes(b".txt", "big"),)
        yield b"csv\0", (int.from_bytes(b"\0csv", "big"),)
        yield b"\xff" * 4 + b"\0", (2**32 - 1,)
        yield b"short\0.csv.tmp\0", args
        yield b"x" * 255 + b".txt\0.csv\0", args
        bad = [good + b"incomplete", good + b"\0", b"\0", [*good, 256, 0]]
        long = b"x" * (LIMIT - 5) + b".csv\0"
    else:
        good = record(b"") + record(b"\0\x11\x12\x80") + record(b"\x7f")
        assert bursts(good, *args) == record(b"\0\0\x01\x6f")
        yield good, (0, 255)
        yield good, (255, 0)
        yield good, (256, 0)
        yield good, (0, 256)
        yield record(bytes(range(256))), args
        # A length marker of 255 must not trigger the first record.
        yield record(b"\x7f" * 255) + record(b"\x80"), args
        bad = [good + record(b"\x01")[:-4] + MARKER.pack(2),
               good + MARKER.pack(-1) + b"x" + MARKER.pack(1),
               good + MARKER.pack(2**31 - 1), [1, 0, 0, 0, 256, 1, 0, 0, 0]]
        bad += [good + record(b"\xff")[:cut] for cut in range(1, 9)]
        long = record(b"x" * (LIMIT - 9) + b"\xff")
    for data in bad:
        assert oracle(data, *args) is None
        yield data, args
    yield b"", args
    yield long, args
    yield long + b"x", args
    yield good, args


def batch(oracle, flags):
    if oracle is paths:
        return b"".join(f"run-{i:07d}".encode() + (b".csv\0" if keep else b".txt\0")
                        for i, keep in enumerate(flags))
    return b"".join(record(bytes([0, i % 128, 12, 0, 4, 17, 1, 128 if keep else 127]))
                    for i, keep in enumerate(flags))


def price(source, n):
    text = invoke("price", source, n)
    return tuple(map(int, re.search(r"steps<=(\d+) cells<=(\d+) frames<=(\d+)", text).groups()))


def check(tmp, oracle, defaults, *, packed=False):
    source = EX / f"{oracle.__name__}.lor"
    wasm = tmp / source.with_suffix(".wasm").name
    caps = ("--pages", 1, "--allow", "Calls=1")
    if packed:
        caps += ("--packed",)
    compiled = invoke("compile", source, wasm, *caps)
    binary = ("--wasm", wasm) if packed else ()
    assert invoke("certify", source, wasm, *caps) == compiled
    bill = report(compiled)
    assert bill["pages"] == 1
    base = price(source, 0)[0]
    rate = price(source, 1)[0] - base
    assert price(source, LIMIT) == (rate * LIMIT + base, 2 * LIMIT, 1)
    meter = Module(wasm.read_bytes()) if WABT else None
    cases = []

    def add(data, args=defaults, *, short=None, calls=1, accept=True, replay=True):
        n = len(data)
        budget = [rate * n + base, 2 * n, 1]
        if short is not None:
            budget[short] -= 1
        payload = oracle(data, *args)
        if n > LIMIT or short is not None:
            status = 0
        elif payload is None:
            status = 1
        elif not calls:
            status = 2
        else:
            status = 4 if accept else 3
        spent = int(status >= 3)
        expected = dict(status=status, sent=list(payload) if spent else None,
                        spent=spent, remaining=calls - spent)
        caps = [*budget, calls, *args]
        if packed and any(x > 255 for x in data):
            expect("fit a byte", invoke("trace", source, *binary, ",".join(map(str, data)),
                                        *caps, reject=True))
            return
        cases.append(((list(data), caps, accept), expected))
        if not replay:
            return
        if isinstance(data, bytes):
            file = tmp / "input"
            file.write_bytes(data)
            wire = ("--bytes", file)
        else:
            wire = (",".join(map(str, data)),)
        text = invoke("trace", source, *binary, *wire, *caps, *([] if accept else ["--refuse"]))
        check_sent(text, expected)
        if meter and n <= 512:
            ran = meter.run(data, [n, *caps], accept, limit=bill["ops"])
            assert (ran.status, ran.sent) == (status, expected["sent"])
            assert ran.loads == ran.stores == (n if status else 0)
            expect(f"ops={ran.ops} stack={ran.stack} control={ran.control}", text)

    for data, args in fixtures(oracle, defaults):
        add(data, args)
    mixed = batch(oracle, [False, True, True, False, False, True, False])
    for short in range(3):
        add(mixed, short=short)
    add(mixed, calls=0)
    add(mixed[:-1], calls=0)
    add(mixed, calls=3, accept=False)
    add(batch(oracle, [True, False] * 32 + [True]))
    # Discarding the final record does not refund its scratch high-water mark.
    for flags in ([False] * 4, [True, False, False, False], [False, False, True, True]):
        data = batch(oracle, flags)
        wire = ",".join(map(str, data))
        trace = invoke("trace", source, *binary, wire, *price(source, len(data)), 1, *defaults)
        used = 16 * (sum(flags[:-1]) + 1)
        expect(f"cells={len(data) + used} frames=1", trace)
    print(f"Checked {len(cases) + 3} source requests for {source.name}")
    if NODE:
        for flags in product((False, True), repeat=7):
            add(batch(oracle, flags), replay=False)
        add(batch(oracle, [True, False] * 256), replay=False)
        actual = engine(wasm, [row for row, _ in cases])
        for (params, expected), got in zip(cases, actual, strict=True):
            assert expected == got, (params[0][:40], params[1:], expected, got)
        print(f"Checked {len(cases)} requests on one Node instance for {source.name}")


def unfinished(tmp):
    # The filters always end on a delimiter. Check the other return path too.
    source, wasm = tmp / "tail.lor", tmp / "tail.wasm"
    source.write_text("""stream tail(mut array dst, array input, word keep) returns word steps infer {
  emit dst 7;
  finish dst 0;
  emit dst 8;
  finish dst keep;
  emit dst 9;
  finish dst 0;
  emit dst 10;
  return 1;
}
plugin tail upto 1 publish with quota(Calls);
""")
    bill = report(invoke("compile", source, wasm))
    # The count and mark are the last two locals in a pass without scans.
    # Turn a restore into a no-op while keeping a valid Wasm instruction stream.
    count, mark = bill["locals"] - 2, bill["locals"] - 1
    restore = bytes([0x20, mark, 0x21, count])
    wrong = tmp / "wrong.wasm"
    module = wasm.read_bytes()
    assert module.count(restore) == 3
    wrong.write_bytes(module.replace(restore, bytes([0x20, count, 0x21, count]), 1))
    invoke("certify", source, wrong, reject=True)
    rows, replies = [], []
    for keep in (2, 0, 2**32 - 1):
        args = [*price(source, 0), 1, keep]
        reply = dict(status=4, sent=[8, 10] if keep else [10], spent=1, remaining=0)
        trace = invoke("trace", source, "-", *args)
        check_sent(trace, reply)
        expect(f"cells={2 if keep else 1} frames=1", trace)
        rows.append(([], args, True))
        replies.append(reply)
    if NODE:
        assert engine(wasm, rows) == replies


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        unfinished(Path(folder))
        check(Path(folder), paths, (CSV,))
        check(Path(folder), bursts, (128, 17))
