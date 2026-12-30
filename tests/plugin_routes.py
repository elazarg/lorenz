"""Check argument routing, early exits and the limits of long plugin pipelines."""
import argparse
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

import plugin_readers
import source
from plugin_chain import compare
from plugin_meter import Module
from plugins import NODE, ROOT, WABT, engine, expect, invoke, report

PASSES = """stream join(mut array dst, array xs, array ys, word tag, word valid) returns word
    budget steps 6*len(xs) + 6*len(ys) + 10 width len(xs) + len(ys) + 1 {
  for x in xs { emit dst x; }
  for y in ys { emit dst y; }
  emit dst tag;
  return valid;
}
stream stamp(mut array dst, array xs, word tag) returns word
    budget steps 6*n + 10 width n + 1 {
  for x in xs { emit dst x; }
  emit dst tag;
  return tag;
}
plugin join upto 4 then stamp then join then join"""


def mutations(tmp, src, wasm, request, reply):
    binary = wasm.read_bytes()
    # The fourth helper takes the last external length and words 5 and 6.
    # Redirecting it to the third helper or reusing its length is well typed.
    site = bytes.fromhex("20 07 20 0d 20 0e 10 05")
    assert binary.count(site) == 1
    bad = tmp / "wrong.wasm"
    for change, why in [(site[:-1] + b"\x04", "expected 5, found 4"),
                        (b"\x20\x06" + site[2:], "expected 7, found 6")]:
        bad.write_bytes(binary.replace(site, change))
        if shutil.which("wasm-validate"):
            subprocess.run(["wasm-validate", bad], check=True, timeout=10)
        expect(why, invoke("certify", src, bad, reject=True))

    # Pad the function count and last helper's type index with legal LEBs.
    section = bytes.fromhex("03 07 06 01 02 03 04 05 06")
    assert binary.count(section) == 1
    padded = tmp / "padded.wasm"
    padded.write_bytes(binary.replace(section, bytes.fromhex("03 09 86 00 01 02 03 04 05 86 00")))
    assert report(invoke("certify", src, padded))["bytes"] == len(binary) + 2
    if NODE:
        assert plugin_readers.node(padded, *request, "--certify", src) == reply


def route(tmp, count):
    src, wasm = tmp / "route.lor", tmp / f"route{count}.wasm"
    src.write_text(PASSES + (" then stamp" if count == 5 else "") + " publish with quota(Calls);")
    text = invoke("compile", src, wasm)
    assert text == invoke("certify", src, wasm)
    bill = report(text)
    meter = Module(wasm.read_bytes()) if WABT else None
    if meter:
        assert meter.cuts == (2, 2, 3, 4, 4)[:count]
        offsets = [meter.buffers[i % 2][0] for i in range(count)]
        expect(f"scratch_offset={offsets[-1]} intermediate_offset=" +
               ",".join(map(str, offsets[:-1])) + " guest_frames=2", text)

    readers = [[10, 11], [20], [30, 31, 32], [40, 41, 42, 43]]
    words = [100, 1, 101, 102, 1, 103, 1, 104][:count+3]
    out = [10, 11, 20, 100, 101, 30, 31, 32, 102, 40, 41, 42, 43, 103, 104]
    widths = [4, 5, 9, 14, 15][:count]
    # Each pass appends one tag. Its grant including dispatch and validation
    # is 6*(width-1) + 10 + 2. Settlement costs another two steps.
    cells = 10 + max(x+y for x, y in zip(widths, widths[1:]))
    price = (6*(sum(widths)+count)+2, cells, ",".join(map(str, widths[:-1])))
    lengths = [2, 1, 3, 4] + widths
    sources = [(0, 1), (4,), (5, 2), (6, 3), (7,)]
    rows, replies = [], []
    # The validity word is the last word argument of each pass.
    for failure, slot in enumerate([None, 1, 2, 4, 6, 7][:count+1]):
        params = words.copy()
        if slot is not None:
            params[slot] = 0
        payload = None if failure else out[:widths[-1]]
        for r, reads in compare(src, wasm, (), meter, bill, rows, replies, readers, params,
                                price, payload, full=not failure):
            executed = failure or count
            assert r.stores == sum(widths[:executed])
            assert reads == [(k, 4*i) for stage in sources[:executed] for k in stage
                             for i in range(lengths[k])]
    if NODE:
        assert engine(wasm, rows) == replies
    if count == 5:
        request = [*plugin_readers.wire(readers), *price[:2], 1, 1, *words]
        mutations(tmp, src, wasm, request, replies[0])


# Each pass has an independent output width. The largest live pair can
# move between passes in the very same module. The even and odd maxima
# can also occur too far apart to be live at the same time.
INDEPENDENT = """stream copy(mut array out, array xs) returns word budget steps 6*n + 10 width n {
  for x in xs { emit out x; }
  return 1;
}
stream takeRight(mut array out, array xs, array ys) returns word
    budget steps 6*len(ys) + 10 width len(ys) {
  for y in ys { emit out y; }
  return 1;
}
plugin copy upto 8 then takeRight then takeRight then takeRight then takeRight publish with quota(Calls);
"""


def live_pairs(tmp):
    src, wasm = tmp / "pairs.lor", tmp / "pairs.wasm"
    src.write_text(INDEPENDENT)
    text = invoke("compile", src, wasm)
    assert text == invoke("certify", src, wasm)
    bill = report(text)
    meter = Module(wasm.read_bytes()) if WABT else None
    rows, replies = [], []
    for widths in ([1, 8, 3, 1, 7], [8, 5, 1, 2, 1], [2, 1, 7, 6, 2],
                   [1, 2, 1, 8, 8], [7, 0, 0, 6, 0], [0]*5):
        readers = [[i]*n for i, n in enumerate(widths, 1)]
        cells = sum(widths) + max(x+y for x, y in zip(widths, widths[1:]))
        steps = 6*sum(widths) + 62
        price = (steps, cells, ",".join(map(str, widths[:-1])))
        for r, _ in compare(src, wasm, (), meter, bill, rows, replies,
                            readers, [], price, readers[-1]):
            assert r.stores == sum(widths)
        args = list(plugin_readers.wire(readers))
        traced = invoke("trace", src, "--wasm", wasm, *args, steps, cells, 1, 1)
        expect(f"cells={cells} frames=1", traced)
    if NODE:
        assert engine(wasm, rows) == replies


def limits(tmp):
    src, wasm = tmp / "echo.lor", tmp / "echo.wasm"

    def echo(count, extra=""):
        src.write_text(f"""stream echo(mut array dst, array xs{extra}) returns word
    budget steps 6*n + 10 width n {{
  for x in xs {{ emit dst x; }}
  return 1;
}}
plugin echo upto 4""" + " then echo"*(count-1) + " publish with quota(Calls);")

    echo(64)
    expect("steps<=1538 cells<=6", invoke("price", src, 2))
    invoke("compile", src, wasm, "--baseline")
    result = invoke("trace", src, "--wasm", wasm, "3,4", 1538, 6, 1, 1)
    expect("status=4 sent=[3,4] spent=1", result)
    expect("work=706 cells=6 frames=1", result)
    expect("status=0 sent=none spent=0", invoke("trace", src, "--wasm", wasm, "3,4", 1538, 5, 1, 1))
    echo(65)
    expect("at most 64 stages", invoke("check", src, reject=True))

    # Computing each reader maximum once keeps this gate small. Expanding
    # the previous maximum in every arm used to exceed the expression limit.
    wasm = tmp / "extra.wasm"
    echo(16, ", array other")
    expect("steps<=386 cells<=38", invoke("price", src, *([2]*17)))
    bill = report(invoke("compile", src, wasm, "--baseline", "--bytes", 4096))
    assert bill == report(invoke("certify", src, wasm))
    meter = Module(wasm.read_bytes()) if WABT else None
    rows, replies = [], []
    readers = [[i, i+1] for i in range(1, 18)]
    quote = (386, 38, ",".join(["2"]*15))
    for r, _ in compare(src, wasm, (), meter, bill, rows, replies, readers, [], quote, readers[0]):
        assert r.stores == 32
    if NODE:
        assert engine(wasm, rows) == replies


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lorenz", type=Path, default=ROOT / ".lake/build/bin/lorenz")
    source.CLI = plugin_readers.CLI = parser.parse_args().lorenz.resolve()
    with TemporaryDirectory() as folder:
        route(Path(folder), 4)
        route(Path(folder), 5)
        live_pairs(Path(folder))
        limits(Path(folder))
    print(f"Checked plugin routing and expansion limits (Node={bool(NODE)}, WABT={bool(WABT)})")
