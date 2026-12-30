"""Match RGB24 records against byte expansion and a flat-reader counted loop."""
import argparse
from functools import cache
import json
from pathlib import Path
from random import Random
from struct import iter_unpack
from tempfile import TemporaryDirectory

import plugin_readers
import source
from plugin_chain import grants
from plugin_csv import check_sent
from plugin_meter import MASK, Module
from plugin_readers import node
from plugins import EX, NODE, ROOT, WABT, engine, expect, invoke, report

RGB = EX / "rgba.lor"
LIMIT = 28086
MIXED = ("--byte-input", "--pages", 1)
# Keep the same input format and one-page limit without record bindings.
COUNTED = """stream rgba(mut array out, array pixels) returns word steps infer {
  let i = 0;
  repeat min(len(pixels) / 3, 9362) {
    if index r = i in pixels {
      if index g = i + 1 in pixels {
        if index b = i + 2 in pixels {
          if (r | g | b) > 255 { break; }
          else { emit out r | (g << 8) | (b << 16) | 4278190080; }
        }
      }
    }
    set i = i + 3;
  }
  return i == len(pixels);
}
plugin rgba upto 28086 publish with quota(Calls);
"""


def expand(xs):
    if len(xs) % 3 or any(x > 255 for x in xs):
        return None
    out = bytearray([255]) * (4 * (len(xs) // 3))
    for channel in range(3):
        out[channel::4] = bytes(xs[channel::3])
    return out


def build(src, wasm, flags):
    text = invoke("compile", src, wasm, *flags)
    assert text == invoke("certify", src, wasm, *flags)
    bill = report(text)
    assert bill["pages"] == (1 if flags else 3)
    assert bill["bytes"] == wasm.stat().st_size
    expect(f"scratch_offset={28088 if flags else 4*LIMIT}", text)

    @cache
    def quote(n):
        q = json.loads(invoke("certify", src, wasm, *flags, "--lengths", n, "--quote-json"))
        if src == RGB:
            width = n // 3
            steps = 38*width + 16
        else:
            width = min(n, LIMIT//3)
            steps = 37*width + 2*min(n, LIMIT//3-1) + 19
        assert q["source"] == dict(steps=steps, cells=n+width, frames=1, calls=1)
        assert q["guest"]["ops"] <= bill["ops"]
        if flags:
            assert (q["inputElementBytes"], q["outputElementBytes"]) == (1, 4)
        return steps, n + width, q["guest"]["ops"]

    return quote


def compare(src, wasm, flags, samples):
    quote = build(src, wasm, flags)
    meter = Module(wasm.read_bytes()) if WABT else None
    rows, expected = [], []
    for xs in samples:
        n = len(xs)
        raw = expand(xs)
        words = None if raw is None else [w for w, in iter_unpack("<I", raw)]
        steps, cells, cap = quote(min(n, LIMIT))
        full = src == RGB and flags and n in (0, 4, 6)
        wire = None
        if n <= 6:
            wire = (",".join(map(str, xs)) or "-",)
        elif not NODE:
            path = wasm.with_suffix(".rgb")
            path.write_bytes(bytes(xs))
            wire = ("--bytes", path)
        for work, room, depth, calls, ack in grants(steps, cells, full):
            denied = n > LIMIT or work < steps or room < cells or not depth
            status = 0 if denied else 1 if words is None else 2 if not calls else 4 if ack else 3
            spent = int(status >= 3)
            args = [work, room, depth, calls]
            reply = dict(status=status, sent=words if spent else None, spent=spent, remaining=calls-spent)
            rows.append((xs, args, ack))
            expected.append(reply)
            if wire:
                trace = invoke("trace", src, "--wasm", wasm, *wire, *args,
                               *([] if ack else ["--refuse"]))
                check_sent(trace, reply)
            if meter and (n <= 12 or (src == RGB and flags and n == LIMIT)):
                reads, writes = [], []
                r = meter.run(xs, [n, *args], ack, limit=cap, reads=reads, writes=writes)
                assert (r.status, r.sent) == (status, reply["sent"])
                if wire:
                    expect(f"ops={r.ops} stack={r.stack} control={r.control}", trace)
                # Records reject tails before any work. The counted loop visits the prefix.
                visited = stored = n // 3
                if denied or (src == RGB and n % 3):
                    visited = stored = 0
                elif words is None and n % 3 == 0:
                    stored = next(i for i, x in enumerate(xs) if x > 255) // 3
                    visited = stored + 1
                stride, base = (1, 28088) if flags else (4, 4*LIMIT)
                assert reads == [(0, i*stride) for i in range(visited*3)]
                assert writes == [base+4*i for i in range(stored)]
    if NODE:
        for i, (got, want) in enumerate(zip(engine(wasm, rows), expected, strict=True)):
            assert got == want, (wasm.name, i, rows[i][1])
    return quote


def trace_layout(tmp, image):
    grant = (92, 8, 1, 1)
    csv = "255,0,0,0,128,255"
    raw = tmp / "pixels"
    raw.write_bytes(bytes(map(int, csv.split(","))))
    replay = invoke("trace", RGB, "--wasm", image, csv, *grant)
    expect("sent=[4278190335,4294934528]", replay)
    assert invoke("trace", RGB, csv, *grant, "--byte-input") == replay
    assert invoke("trace", RGB, "--byte-input", "--bytes", raw, *grant) == replay
    raw.write_bytes(bytes(4))
    expect("byte files", invoke("trace", RGB, "--u32le", raw, *grant, "--byte-input", reject=True))
    # An unfunded call is denied before any element has to fit in a byte.
    expect("status=0", invoke("trace", RGB, "--byte-input", "1,256,2", 53, 4, 1, 1))
    expect("fit a byte", invoke("trace", RGB, "--byte-input", "1,256,2", 54, 4, 1, 1, reject=True))
    for flags, error in [
        (("--byte-input", "--byte-input"), "duplicate --byte-input"),
        (("--byte-input", "--packed"), "choose --packed or --byte-input"),
        (("--wasm", image, "--byte-input"), "--wasm determines the layout"),
        (("--packed",), "scratch write"),
    ]:
        expect(error, invoke("trace", RGB, *flags, csv, *grant, reject=True))
    expect("requires trace", invoke("run", RGB, csv, *grant, "--byte-input", reject=True))
    expect("single-stage", invoke("trace", EX / "framed-payout.lor", "--byte-input",
                                  "-", "--reader", "-", 100, 5, 1, 1, 0, reject=True))


def check(tmp):
    flat, image = tmp / "counted.lor", tmp / "rgba.wasm"
    flat.write_text(COUNTED)
    full = list(Random(5127).randbytes(LIMIT))
    sample = [255, 1, 2, 0, 127, 255]
    samples = [[], [1], [1, 2], [0, 0, 0], [255]*3, sample[:4], sample[:5], sample,
               full, full[:-1], full[:-2], full+[0], sample]
    counted = compare(flat, tmp / "flat.wasm", MIXED, samples)
    records = compare(RGB, image, MIXED, samples)
    trace_layout(tmp, image)
    assert records(6)[1] == 8 < counted(6)[1] == 12
    assert records(LIMIT)[1] == counted(LIMIT)[1] == 37448
    for n in (0, 1, 2, 3, 4, 5, 6, LIMIT):
        expect(f"width={n//3}", invoke("price", RGB, "rgba", n))
    bad = [sample[:i]+[x]+sample[i+1:] for i, x in enumerate([256, MASK, 256, MASK, 256, MASK])]
    compare(RGB, tmp / "words.wasm", (), [sample, *bad])
    invoke("certify", RGB, image, reject=True)
    expect("byte", invoke("trace", RGB, "--wasm", image, "1,256,2", MASK, MASK, 1, 1, reject=True))
    # A client cannot override the complete-record requirement.
    forced = tmp / "forced.lor"
    forced.write_text(RGB.read_text().replace("publish with", "accept 1 publish with"))
    forced_image = tmp / "forced.wasm"
    invoke("compile", forced, forced_image, *MIXED)
    tails = [(sample[:n], [MASK, MASK, 1, 1], True) for n in (1, 4, 5)]
    invalid = dict(status=1, sent=None, spent=0, remaining=1)
    for xs, args, _ in tails:
        wire = ",".join(map(str, xs))
        check_sent(invoke("trace", forced, "--wasm", forced_image, wire, *args), invalid)
    if NODE:
        assert engine(forced_image, tails) == [invalid]*len(tails)
    wider = tmp / "larger.lor"
    wider.write_text(RGB.read_text().replace(str(LIMIT), str(LIMIT+3)))
    expect("pages=2", invoke("target", wider, *MIXED, reject=True))
    if NODE:
        src, dst = tmp / "raw.rgb", tmp / "result.rgba"
        for data in (full[:-2], full[:-1], full):
            src.write_bytes(bytes(data))
            args = [*records(len(data))[:2], 1, 1]
            r = node(image, "--bytes", src, *args, "--write-u32le", dst, "--certify", RGB, *MIXED)
            if len(data) < LIMIT:
                assert r["status"] == 1 and not dst.exists()
            else:
                assert r["status"] == 4 and dst.read_bytes() == expand(data)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lorenz", type=Path, default=ROOT / ".lake/build/bin/lorenz")
    source.CLI = plugin_readers.CLI = parser.parse_args().lorenz.resolve()
    with TemporaryDirectory() as folder:
        check(Path(folder))
    print(f"Checked complete RGB records, partial tails and one-page RGBA output (Node={bool(NODE)}, WABT={bool(WABT)})")
