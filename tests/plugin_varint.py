"""Cross-check unsigned LEB128 streams using canonical lengths and independent Wasm replay."""
import argparse
import json
from pathlib import Path
import random
import re
from tempfile import TemporaryDirectory

import source
from plugin_chain import grants
from plugin_csv import check_sent
from plugin_meter import MASK, Module
from plugin_repeat import VARINT, leb128
from plugins import EX, NODE, ROOT, WABT, engine, expect, invoke, report

DECODE = EX / "unvarint.lor"
LIMIT = 13104


def check_image(name, wasm):
    """Match the exact binaries used in the kernel-checked round trip."""
    lean = (ROOT / "Proofs/VarintBytes.lean").read_text()
    body = lean.split(f"def {name}Bytes : ByteArray := ⟨#[", 1)[1].split("]", 1)[0]
    image = bytes(int(byte, 16) for byte in re.findall(r"0x([0-9a-fA-F]{2})", body))
    assert image == wasm.read_bytes(), f"{name} differs from the checked image"


def layout(tmp):
    for args, error in [
        (["--byte-input"], "duplicate --byte-input"),
        (["--packed"], "choose --packed or --byte-input"),
        (["--owner", "appendAll", "--upto", 4], "single-stage"),
        (["--word", "decode"], "single-stage"),
    ]:
        expect(error, invoke("target", DECODE, "--byte-input", *args, reject=True))
    expect("single-stage", invoke("target", EX / "framed-payout.lor", "--byte-input", reject=True))

    # One extra byte moves the start of the 256 counters by four bytes.
    hist = EX / "byte-histogram.lor"
    (tmp / "histogram.lorlib").write_bytes((ROOT / "lib/histogram.lorlib").read_bytes())
    extra = tmp / "extra.lor"
    extra.write_text(hist.read_text().replace("../../lib/", "").replace("64512", "64513"))
    expect("scratch_offset=64512", invoke("target", hist, "--byte-input", "--pages", 1))
    expect("scratch_offset=64516", invoke("target", extra, "--byte-input"))
    expect("pages=2", invoke("target", extra, "--byte-input", "--pages", 1, reject=True))


def decode(data):
    """Decode whole groups as unbounded integers. Also predict reads and tentative stores."""
    start, words = 0, []
    for end, b in enumerate(data, 1):
        if b > 255 or (end-start == 5 and b >= 128):
            return None, end, len(words)
        if b < 128:
            value = sum((digit % 128) << (7*i) for i, digit in enumerate(data[start:end]))
            shortest = max(1, (value.bit_length()+6)//7)
            if value > MASK or end-start != shortest:
                return None, end, len(words)
            words.append(value)
            start = end
    return words if start == len(data) else None, len(data), len(words)


def roundtrips(tmp, rng):
    wasm = tmp / "encode.wasm"
    built = invoke("compile", VARINT, wasm)
    assert built == invoke("certify", VARINT, wasm)
    check_image("encoder", wasm)
    boundaries = [x for k in (7, 14, 21, 28, 31) for x in (2**k-1, 2**k, 2**k+1)]
    batches = [[], [0, 1, 624485, MASK], boundaries, [MASK]*2620 + [0]*4]
    for _ in range(64):
        batches.append([rng.getrandbits(rng.randrange(33)) for _ in range(rng.randrange(1, 50))])
    rows = [(xs, [70*len(xs)+7, 6*len(xs), 1, 1], True) for xs in batches]
    encoded = [leb128(xs) for xs in batches]
    if NODE:
        actual = engine(wasm, rows)
        for reply, data in zip(actual, encoded, strict=True):
            assert reply == dict(status=4, sent=data, spent=1, remaining=0)
        encoded = [reply["sent"] for reply in actual]
    if WABT:
        meter, cap = Module(wasm.read_bytes()), report(built)["ops"]
        for (xs, args, _), data in zip(rows, encoded, strict=True):
            result = meter.run(xs, [len(xs), *args], limit=cap)
            assert (result.status, result.sent) == (4, data)
    for words, data in zip(batches, encoded, strict=True):
        assert decode(data)[0] == words
    return encoded


def inputs(tmp):
    rng = random.Random(8493)
    encoded = roundtrips(tmp, rng)
    # A completed prefix must stay private on any later failure. A zero
    # group inside a word can still be followed by a significant group.
    focus = [[], [0], [128, 128, 1], [255]*4+[15], [128], [1, 128, 0, 9],
             [255]*4+[16, 0], [128]*5+[1], [1, 2, 3, 128]]
    bulk = encoded + [[127]*LIMIT, [0]*(LIMIT+1)]
    for digit in range(256):
        bulk.append([255]*4 + [digit, 42])
    for size in range(1, 5):
        bulk.extend([[1]+[128]*size, [1]+[255]*size+[0, 7]])
    for _ in range(128):
        bulk.append(list(rng.randbytes(rng.randrange(1, 48))))
    return focus, bulk


def build(tmp, mixed):
    wasm = tmp / ("mixed.wasm" if mixed else "words.wasm")
    flags = ("--byte-input", "--pages", 1) if mixed else ()
    opts = (*flags, "--lengths", LIMIT)
    built = invoke("compile", DECODE, wasm, *opts)
    assert built == invoke("certify", DECODE, wasm, *opts)
    quote = json.loads(invoke("certify", DECODE, wasm, *opts, "--quote-json"))
    bill = report(built)
    assert quote["source"] == dict(steps=42*LIMIT+13, cells=2*LIMIT, frames=1, calls=1)
    assert bill["pages"] == quote["guest"]["pages"] == (1 if mixed else 2)
    assert bill["bytes"] == wasm.stat().st_size
    assert bill["ops"] == quote["guest"]["ops"]
    invoke("certify", DECODE, wasm, *opts, "--request-ops", bill["ops"]-1, reject=True)
    stride = 1 if mixed else 4
    expect(f"scratch_offset={stride*LIMIT}", built)
    if mixed:
        check_image("decoder", wasm)
        invoke("target", DECODE, *opts, "--candidate", tmp / "words.wasm", reject=True)
        invoke("target", DECODE, *opts, "--candidate", wasm, "--min", "request-ops")
        assert (quote["inputElementBytes"], quote["outputElementBytes"]) == (1, 4)
        invoke("certify", DECODE, wasm, reject=True)
        invoke("certify", DECODE, tmp / "words.wasm", *flags, reject=True)
        trace = ("trace", DECODE, "--wasm", wasm, "256")
        expect("byte", invoke(*trace, 55, 2, 1, 1, reject=True))
        expect("status=0", invoke(*trace, 54, 2, 1, 1))
    else:
        invoke("target", DECODE, "--pages", 1, reject=True)
        expect("scratch write", invoke("target", DECODE, "--packed", reject=True))

    return wasm, bill, stride


def check(tmp, samples, mixed):
    wasm, bill, stride = build(tmp, mixed)
    meter = Module(wasm.read_bytes()) if WABT else None
    focus, bulk = samples
    if not mixed:
        focus = focus + [[256], [7, MASK], [129, 256, 1]]
    rows, expected = [], []
    for i, data in enumerate(focus + bulk):
        n = len(data)
        payload, loads, stores = decode(data)
        steps, cells = 42*n+13, 2*n
        feed = None
        if n >= LIMIT:
            wire = tmp / "wire"
            wire.write_bytes(bytes(data))
            feed = ("--bytes", wire)
        elif i < len(focus):
            feed = (",".join(map(str, data)) or "-",)
        for work, room, depth, calls, ack in grants(steps, cells, i < len(focus)):
            denied = n > LIMIT or work < steps or room < cells or not depth
            status = 0 if denied else 1 if payload is None else 2 if not calls else 4 if ack else 3
            spent = int(status >= 3)
            reply = dict(status=status, spent=spent, sent=payload if spent else None, remaining=calls-spent)
            args = [work, room, depth, calls]
            rows.append((data, args, ack))
            expected.append(reply)
            if meter:
                reads, writes = [], []
                r = meter.run(data, [n, *args], ack, limit=bill["ops"], reads=reads, writes=writes)
                assert (r.status, r.sent) == (status, reply["sent"]), (wasm.name, i, args, r)
                assert r.stack <= bill["stack"] and r.control <= bill["control"]
                if n == stores == LIMIT:  # Every byte terminates a word and takes the longest path.
                    assert (r.ops, r.stack, r.control) == (bill["ops"], bill["stack"], bill["control"])
                assert reads == [(0, stride*j) for j in range(0 if denied else loads)]
                assert writes == [stride*LIMIT+4*j for j in range(0 if denied else stores)]
            if feed:
                text = invoke("trace", DECODE, "--wasm", wasm, *feed, *args,
                              *([] if ack else ["--refuse"]))
                check_sent(text, reply)
                if meter:
                    expect(f"ops={r.ops} stack={r.stack} control={r.control}", text)
    if NODE:
        for i, (want, got) in enumerate(zip(expected, engine(wasm, rows), strict=True)):
            assert want == got, (wasm.name, i, want, got)
    return len(rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lorenz", type=Path, default=ROOT / ".lake/build/bin/lorenz")
    source.CLI = parser.parse_args().lorenz.resolve()
    with TemporaryDirectory() as folder:
        tmp = Path(folder)
        layout(tmp)
        samples = inputs(tmp)
        total = sum(check(tmp, samples, mixed) for mixed in (False, True))
    print(f"Checked {total} canonical varint requests (Node={bool(NODE)}, WABT={bool(WABT)})")
