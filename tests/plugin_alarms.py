"""A packet allowance bounds the final scratch buffer, even with no earlier pass."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import plugin_readers
import source
from plugin_chain import compare
from plugin_files import words
from plugin_handoff import COPIES
from plugin_meter import MASK, Module
from plugin_readers import node
from plugins import EX, NODE, ROOT, WABT, engine, expect, invoke, report

SOURCE = EX / "alarms.lor"
N = 16128
TARGET = ("--pages", 1, "--ops", 1120625, "--allow", "Calls=1")


def packet(samples, floor, slots):
    if slots < 2:
        return None
    positions = [i for i, x in enumerate(samples) if x >= floor]
    if 1 + len(positions) <= min(slots, 256):
        return [0, *positions]
    return [1, len(positions)]


def build(src, wasm, extra=()):
    text = invoke("compile", src, wasm, *TARGET, *extra)
    assert text == invoke("certify", src, wasm, *TARGET, *extra)
    bill = report(text)
    assert bill["pages"] == 1 and bill["bytes"] == wasm.stat().st_size
    return (Module(wasm.read_bytes()) if WABT else None), bill


def requests():
    # Fill the whole page, including an updated position in its last word.
    # Follow it with short and invalid requests on the same instance.
    yield [0]*(N-255) + [MASK]*255, MASK, 256
    yield [1, 5, 4, 7, MASK], 5, 4
    yield [1, 5, 4, 7, MASK], 5, 3
    yield [], 0, 0
    yield [], 0, 1
    yield [], 0, 2
    yield [MASK], MASK, 1
    yield [0], 0, 2
    yield [0, 0], 0, 2
    for slots in (64, 255, 256, 257, MASK):
        limit = min(slots, 256)
        for hits in (limit-1, limit):
            yield [1]*hits, 1, slots


def single(wasm):
    meter, bill = build(SOURCE, wasm)
    if meter:
        assert meter.caps == [N] and meter.scratch == 4*N and len(meter.functions) == 2
    rows, replies = [], []
    for data, floor, slots in requests():
        n, width = len(data), min(slots, 256)
        hits = sum(x >= floor for x in data)
        price = (29*n + 3874, n + width, None)
        for r, reads in compare(SOURCE, wasm, (), meter, bill, rows, replies, [data],
                                [floor, slots], price, packet(data, floor, slots),
                                priced=True, pending=True, full=n <= 5):
            # Overflow needs no second scan or in-place position updates.
            if hits >= width:
                assert r.loads == n and r.stores == min(width, 2)
            else:
                assert r.loads == 2*n + hits and r.stores == 1 + 2*hits
                assert [i for k, i in reads if k == -1] == [
                    meter.scratch + 4*j for j in range(1, hits+1)]
    if NODE:
        rows.append(([0]*(N+1), [MASK, MASK, 1, 1, 0, 2], True))
        replies.append(dict(status=0, sent=None, spent=0, remaining=1))
        assert engine(wasm, rows) == replies


def binding(tmp, wasm):
    req = ["certify", SOURCE, wasm, "--lengths", N]
    expect("any-words steps<=471586 cells<=16384", invoke(*req))
    expect("requires --words", invoke(*req, "--quote-json", reject=True))
    q = json.loads(invoke(*req, "--words", "1,64", "--quote-json"))
    assert q["schema"] == "lorenz.plugin.v2" and q["words"] == [1, 64] and q["lengths"] == [N]
    assert q["source"] == dict(steps=471586, cells=16192, frames=1, calls=1)
    path, output = tmp / "samples", tmp / "packet"
    path.write_bytes(bytes(N-63) + bytes([1])*63)
    args = [471586, 16192, 1, 1, 1, 64]
    for i, axis in enumerate(("steps", "cells", "frames")):
        short = args.copy()
        short[i] -= 1
        text = invoke("trace", SOURCE, "--wasm", wasm, "--bytes", path, *short)
        expect("work=0 cells=0 frames=0", text)
        assert report(text)["ops"] <= q["guest"]["denialOps"][axis]
    if NODE:
        check = ["--certify", SOURCE, "--words", "1,64", *TARGET]
        save = ["--write-u32le", output, *check]
        expect("word arguments differ", node(wasm, "--bytes", path, *args[:-1], 63,
                                             *save, reject=True))
        assert not output.exists()
        sent = [0, *range(N-63, N)]
        ok = node(wasm, "--bytes", path, *args, *save)
        assert ok == dict(status=4, sent=sent, spent=1, remaining=0)
        assert output.read_bytes() == words(sent)
        # Same certified lengths and words. One more hit changes the offer.
        path.write_bytes(bytes(N-64) + bytes([1])*64)
        refused = node(wasm, "--bytes", path, *args, *save)
        assert refused == dict(status=3, sent=[1, 64], spent=1, remaining=0)
        assert output.read_bytes() == words(sent)


def pipeline(tmp):
    # Two reader lengths precede the words. Each stage uses its own second word.
    src, lib = tmp / "report.lor", tmp / "alarms.lorlib"
    (tmp / "copies.lorlib").write_text(COPIES.replace("array xs,", "array xs, array spare,"))
    body = "export alarms;\n" + SOURCE.read_text().split("plugin alarms")[0]
    lib.write_text(body)
    src.write_text('''use "copies.lorlib";
use "alarms.lorlib";
plugin copies upto (12,5) width <= arg(1)
  then alarms width <= arg(1) publish with quota(Calls);
''')
    other, wrong = tmp / "other.lorlib", tmp / "wrong.lorlib"
    other.write_text(body.replace("x >= floor", "floor <= x").replace("slots", "room"))
    expect("identical admission gates", invoke("relink", src, lib, other))
    wrong.write_text(body.replace("repeat min(slots,", "repeat min(floor,"))
    invoke("check", wrong, "--against", lib)
    expect("cannot prove 'alarms' scratch width <= arg(1)",
           invoke("relink", src, lib, wrong, reject=True))
    inputs = [[0]*9, [1]*4]
    for name, extra in (("base", ()), ("swap", ("--replace", lib, other))):
        wasm = tmp / f"{name}.wasm"
        meter, bill = build(src, wasm, extra)
        rows, replies = [], []
        for take, slots in [(0, 2), (2, 0), (2, 3), (6, 3), (MASK, MASK)]:
            m = min(7, take)
            # The first pass costs 39. The wrapper charges six more steps.
            price = (39 + 29*m + 3870 + 6, 13 + m + min(slots, 256), m)
            list(compare(src, wasm, extra, meter, bill, rows, replies, inputs,
                         [11, take, 4, slots], price, packet([11]*m, 4, slots),
                         priced=True, pending=True, full=slots == 3))
        if NODE:
            assert engine(wasm, rows) == replies


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lorenz", type=Path, default=ROOT / ".lake/build/bin/lorenz")
    source.CLI = plugin_readers.CLI = parser.parse_args().lorenz.resolve()
    with TemporaryDirectory() as folder:
        tmp = Path(folder)
        wasm = tmp / "alarms.wasm"
        single(wasm)
        binding(tmp, wasm)
        pipeline(tmp)
    print(f"Checked packet limits, summaries and final scratch prices (Node={bool(NODE)}, WABT={bool(WABT)})")
