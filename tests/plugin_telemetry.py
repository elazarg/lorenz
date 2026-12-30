"""Check a one-page timestamp report through its single, byte-valued callback."""
import argparse
import os
from pathlib import Path
from tempfile import TemporaryDirectory

import plugin_readers
import source
from plugin_chain import compare
from plugin_files import words
from plugin_meter import MASK, Module
from plugin_readers import node
from plugins import EX, NODE, ROOT, WABT, engine, expect, invoke, report

SOURCE = EX / "telemetry.lor"
LIMITS = (15744, 128, 128)
TARGET = ("--pages", 1, "--ops", 500000, "--allow", "Calls=1")


def packet(times, lows, highs):
    if times != sorted(times) or len(lows) != len(highs):
        return None
    counts = (sum(a <= t <= b for t in times) for a, b in zip(lows, highs))
    return list(b"".join(count.to_bytes(2, "big") for count in counts))


def price(inputs):
    n, lo, hi = map(len, inputs)
    p = min(lo, hi)
    # One sortedness check, p range queries and 9*p + 3 for serialization.
    return 10*n + p*(8*n.bit_length()+45) + 21, n + lo + hi + 3*p, p


def full_page():
    # Counts 255, 256 and 257 straddle the low-byte boundary. The fourth
    # interval covers the entire table and the fifth has reversed ends.
    times = [0]*255 + [1]*256 + [2]*257 + list(range(3, 14977)) + [1 << 31, MASK]
    lows = [0, 1, 2, 0, 3] + list(range(5, 128))
    highs = [0, 1, 2, MASK, 2] + [105*i for i in range(5, 128)]
    inputs = [times, lows, highs]
    assert tuple(map(len, inputs)) == LIMITS
    assert price(inputs) == (177557, 16384, 128)
    return inputs


def calls(wasm, bill, full):
    meter = Module(wasm.read_bytes()) if WABT else None
    rows, replies = [], []
    # Reuse the instance after the full packet. Old suffixes of the three
    # inputs, private counts and output must all be invisible to later calls.
    for inputs in (full, [[4], [0], [MASK]], [[], [0], [MASK]], [[], [], []],
                   [[0, MASK, MASK], [MASK, 0], [MASK, MASK]], [[1, 3, 2], [0], [3]],
                   [[1, 2], [1, 2], [2]], [[1, 2], [1], [1, 2]]):
        payload = packet(*inputs)
        for r, _ in compare(SOURCE, wasm, (), meter, bill, rows, replies, inputs, [],
                            price(inputs), payload, full=inputs is full or payload is None):
            pairs = min(len(inputs[1]), len(inputs[2]))
            assert r.stores == pairs + (len(payload) if payload is not None else 0)

    # Check each reader independently. Endpoint overflow must deny before
    # validation could reject a mismatched pair of lists.
    args = [MASK, MASK, 1, 1]
    for i, limit in enumerate(LIMITS):
        inputs = [[0], [0], [0]]
        inputs[i] = [0]*(limit+1)
        files = []
        for j, xs in enumerate(inputs):
            path = wasm.parent / f"reader{j}"
            path.write_bytes(bytes(xs))
            files.extend(["--reader-bytes" if j else "--bytes", path])
        text = invoke("trace", SOURCE, "--wasm", wasm, *files, *args)
        expect("status=0 sent=none spent=0 remaining=1", text)
        expect("work=0 cells=0 frames=0", text)
        rows.append((inputs, args, True))
        replies.append(dict(status=0, sent=None, spent=0, remaining=1))
    if NODE:
        assert engine(wasm, rows) == replies


def files(tmp, wasm, full):
    times, lows, highs = full
    t, a, b, dest = (tmp / name for name in ("times", "lows", "highs", "packet"))
    t.write_bytes(words(times))
    a.write_bytes(bytes(lows))
    b.write_bytes(words(highs))
    files = ["--u32le", t, "--reader-bytes", a, "--reader-u32le", b]
    steps, cells, _ = price(full)
    payload = packet(*full)
    assert len(payload) == 256 and payload[:10] == [0, 255, 1, 0, 1, 1, 61, 128, 0, 0]
    text = invoke("trace", SOURCE, "--wasm", wasm, *files, steps, cells, 1, 1)
    expect("sent=[" + ",".join(map(str, payload)) + "]", text)
    if not NODE:
        return
    save = ["--write", dest, "--certify", SOURCE, *TARGET]

    def publish(work=steps):
        return node(wasm, *files, work, cells, 1, 1, *save)

    assert publish(steps-1) == dict(status=0, sent=None, spent=0, remaining=1)
    t.write_bytes(words(times[:-1] + [0]))
    assert publish() == dict(status=1, sent=None, spent=0, remaining=1)
    assert not dest.exists()
    t.write_bytes(words(times))
    assert publish() == dict(status=4, sent=payload, spent=1, remaining=0)
    assert dest.read_bytes() == bytes(payload)
    dest.write_bytes(b"existing")
    assert publish() == dict(status=3, sent=payload, spent=1, remaining=0)
    assert dest.read_bytes() == b"existing"


def check(tmp):
    wasm = tmp / "telemetry.wasm"
    # The same page fits both modules. Only a shorter, checked search
    # loop brings the guest ceiling below the application's work limit.
    reference = tmp / "reference.wasm"
    base = report(invoke("compile", SOURCE, reference, "--baseline", "--pages", 1))
    assert base["pages"] == 1 and base["ops"] > 500000
    expect("exceeds target limits", invoke("target", SOURCE, *TARGET, "--baseline", reject=True))
    expect("exceeds target limits", invoke("certify", SOURCE, reference, *TARGET, reject=True))
    compiled = invoke("compile", SOURCE, wasm, *TARGET)
    assert compiled == invoke("certify", SOURCE, wasm, *TARGET)
    bill = report(compiled)
    assert bill["pages"] == 1 and bill["ops"] <= 500000
    # An unchanged scalar client can price this input just as cheaply,
    # but must also reserve for 15,744 pairs of endpoints.
    wide = tmp / "wide.lor"
    counter = os.path.relpath(SOURCE.with_name("ranges.lorlib"), tmp)
    wide.write_text(SOURCE.read_text().replace("ranges.lorlib", counter)
                    .replace("(15744, 128, 128)", "15744"))
    wide_bill = report(invoke("target", wide))
    assert wide_bill["pages"] == 6 and wide_bill["ops"] > bill["ops"]
    assert invoke("price", wide, *LIMITS) == invoke("price", SOURCE, *LIMITS)
    full = full_page()
    calls(wasm, bill, full)
    files(tmp, wasm, full)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lorenz", type=Path, default=ROOT / ".lake/build/bin/lorenz")
    source.CLI = plugin_readers.CLI = parser.parse_args().lorenz.resolve()
    with TemporaryDirectory() as folder:
        check(Path(folder))
    print(f"Checked a one-page, 256-byte telemetry report (Node={bool(NODE)}, WABT={bool(WABT)})")
