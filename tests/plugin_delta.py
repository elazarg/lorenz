"""Check that a mutable visit and a compiled stream agree modulo 2**32."""
from itertools import product
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory

from plugin_chain import compare, compile_checked as chain
from plugin_files import words
from plugin_meter import MASK
from plugin_readers import compile_checked, node
from plugins import EX, NODE, ROOT, engine, expect, invoke

ENCODE = EX / "delta-encode.lor"
DECODE = EX / "delta-decode.lor"
BOTH = EX / "delta-roundtrip.lor"
CODEC = ROOT / "lib/codec.lorlib"


def encode(xs, p):
    return [(x-y) & MASK for x, y in zip(xs, [p, *xs])]


def decode(xs, p):
    out = []
    for x in xs:
        p = (x+p) & MASK
        out.append(p)
    return out


def requests():
    yield [], 0
    yield [MASK, 0, 5, 2], 1
    yield [0, 0, MASK, MASK, 0], MASK
    for n in range(4):
        for p, *xs in product((0, 1, MASK), repeat=n+1):
            yield xs, p
    rng = Random(73)
    for _ in range(20):
        yield [rng.getrandbits(32) for _ in range(rng.randrange(70))], rng.getrandbits(32)


def single(tmp, src, rate, transform, extra=()):
    wasm = tmp / ("swap.wasm" if extra else src.with_suffix(".wasm").name)
    meter, bill = compile_checked(src, wasm, 1, extra, limit=8192)
    rows, replies = [], []
    for i, (xs, p) in enumerate(requests()):
        n = len(xs)
        for r, reads in compare(src, wasm, extra, meter, bill, rows, replies,
                                [xs], [p], (rate*n+7, 2*n, None), transform(xs, p),
                                trace=i < 3, full=i < 3):
            assert reads == [(0, 4*j) for j in range(n)]
            assert r.stores == n
    if NODE:
        assert engine(wasm, rows) == replies
    return wasm.read_bytes()


def together(tmp):
    wasm = tmp / "roundtrip.wasm"
    meter, bill = chain(BOTH, wasm, 1, 1, 7, 5461, 5461)
    rows, replies = [], []
    for i, (xs, p) in enumerate(requests()):
        n = len(xs)
        for q in (p, (p+1) & MASK):
            # Different seeds translate every sample by the same word.
            out = [(x+q-p) & MASK for x in xs]
            for r, reads in compare(BOTH, wasm, (), meter, bill, rows, replies, [xs], [p, q],
                                    (20*n+12, 3*n, n), out, full=i < 3, trace=i < 3):
                assert reads == [(region, 4*j) for region in (0, 1) for j in range(n)]
                assert r.stores == 2*n
    if NODE:
        assert engine(wasm, rows) == replies
    expect("word", invoke("run", BOTH, 99, 32, 3, 1, 1, 0, reject=True))


def files(tmp):
    if not NODE:
        return
    # Feed today's output to an independently compiled decoder. The
    # largest single pass fills a page with the caller and scratch.
    seed = MASK
    xs = [(x**3 - x*101) & MASK for x in range(8192)]
    raw, delta, recovered = [tmp / path for path in ("raw", "delta", "recovered")]
    raw.write_bytes(words(xs))
    for src, file, dst, rate, wanted in (
        (ENCODE, raw, delta, 11, encode(xs, seed)), (DECODE, delta, recovered, 9, xs)
    ):
        n = len(xs)
        result = node(tmp / src.with_suffix(".wasm").name, "--u32le", file, rate*n+7,
                      2*n, 1, 1, seed, "--write-u32le", dst, "--certify", src, "--pages", 1)
        assert result == dict(status=4, sent=wanted, remaining=0, spent=1)
        assert dst.read_bytes() == words(wanted)
    assert recovered.read_bytes() == raw.read_bytes()


def swap(tmp, previous):
    other = tmp / "renamed.lorlib"
    # Preserve every export. Rename state, reverse the addition and
    # recheck both the old client and its byte-level behavior.
    other.write_text(CODEC.read_text().replace("previous + sample", "sample + previous")
                     .replace("previous", "last"))
    extra = ("--replace", CODEC, other)
    assert single(tmp, ENCODE, 11, encode, extra) != previous


def contracts(tmp):
    path = tmp / "visit.lor"
    wasm = tmp / "visit.wasm"
    header = "fn visit(mut array a, word acc) budget steps 20*n + 3"
    entry = "plugin visit upto 10 accept 1 publish with quota(Calls);"
    visit = "for x in a { if x < acc { set x = acc; } else { set acc = x; } }"
    path.write_text(f"{header} {{ {visit} }}\n{entry}")
    expect("steps<=97 cells<=8", invoke("price", path, 4))
    meter, bill = compile_checked(path, wasm, 1, limit=10)
    rows, replies = [], []
    for r, _ in compare(path, wasm, (), meter, bill, rows, replies, [[2, 9, 3, 10]], [5],
                        (97, 8, None), [5, 9, 9, 10]):
        assert r.stores == 4
    if NODE:
        assert engine(wasm, rows) == replies

    # A scan that can leave early would need to copy the untouched suffix.
    for body in ("for x in a { break; }", "for x in a { next; }",
                 "for x in a { repeat 2 { set x = acc; } }", visit + " " + visit):
        path.write_text(f"fn visit(mut array a, word acc) steps infer {{ {body} }}\n{entry}")
        expect("one forward mutable scan", invoke("check", path, reject=True))
    for clause, reason in (("", "must return a validity word"), ("accept result", "no word result")):
        path.write_text(f"{header} {{ {visit} }}\n" + entry.replace("accept 1", clause))
        expect(reason, invoke("check", path, reject=True))


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        tmp = Path(folder)
        original = single(tmp, ENCODE, 11, encode)
        single(tmp, DECODE, 9, decode)
        together(tmp)
        files(tmp)
        swap(tmp, original)
        contracts(tmp)
    print("Checked in-place scans, unsigned delta files, replacement and one-call round trips")
