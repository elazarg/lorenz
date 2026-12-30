"""Check counted loops on fresh inputs including nested exits and changing counts."""
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

from plugin_chain import compare
from plugin_meter import MASK
from plugin_readers import compile_checked
from plugin_width import unpack
from plugins import EX, NODE, engine, expect, invoke, report

REPEAT = EX / "unpack-repeat.lor"
VARINT = EX / "varint.lor"
SNAPSHOT = """stream snapshot(mut array dst, array a, word seed) steps infer {
  let count = seed;
  repeat min(count, 4) {
    set count = 0;
    repeat 2 {
      emit dst count;
      set count = count + 1;
      if seed == 3 { break; }
    }
    finish dst (seed != 2);
    if seed == 4 { break; }
  }
  repeat min(count, 3) { emit dst 9; }
  for x in a {
    repeat min(x, 3) {
      if x == 2 { break; }
      emit dst x;
    }
  }
}
plugin snapshot upto 8 accept 1 publish with quota(Calls);
"""


def leb128(words):
    out = []
    for w in words:
        while w > 127:
            w, digit = divmod(w, 128)
            out.append(128 + digit)
        out.append(w)
    return out


def snapshot(words, seed):
    out = []
    count = seed
    for _ in range(min(count, 4)):
        count = 0
        start = len(out)
        for _ in range(2):
            out.append(count)
            count += 1
            if seed == 3:
                break
        if seed == 2:
            del out[start:]
        if seed == 4:
            break
    out.extend([9] * min(count, 3))
    for x in words:
        if x != 2:
            out.extend([x] * min(x, 3))
    return out


def check(tmp, source, limit, price, reference, cases, bulk=(), *, limits=()):
    wasm = tmp / (source.stem + (limits[0] if limits else "") + ".wasm")
    meter, bill = compile_checked(source, wasm, 1, extra=limits, limit=limit)
    rows, replies = [], []

    def test(words, params, trace):
        expected = reference(words, *params)
        quote = (*price(len(words)), None)
        for r, _ in compare(source, wasm, (), meter, bill, rows, replies,
                            [words], params, quote, expected, full=trace, trace=trace):
            if expected is not None:
                assert r.stores >= len(expected)

    for words, params in cases:
        test(words, params, True)
    if meter or NODE:
        for words in bulk:
            test(words, [], False)
    if NODE:
        assert engine(wasm, rows) == replies
    print(f"Checked {len(rows)} grants for {wasm.stem}")
    return bill


def count_down(tmp):
    old, new = tmp / "before.wasm", tmp / "after.wasm"
    base = invoke("compile", REPEAT, old, "--baseline")
    cap = ("--ops", 600000)
    invoke("target", REPEAT, "--baseline", *cap, reject=True)
    best = invoke("compile", REPEAT, new, *cap)
    assert base == invoke("certify", REPEAT, old)
    assert best == invoke("certify", REPEAT, new, *cap)
    assert report(best)["bytes"] < report(base)["bytes"]
    for binary in old, new:
        expect("steps<=2637 cells<=320", invoke("certify", REPEAT, binary, "--lengths", 64))
        trace = invoke("trace", REPEAT, "--wasm", binary, "2,7,3,42", 177, 20, 1, 1)
        expect("sent=[7,7,42,42,42]", trace)
        expect("work=79 cells=9 frames=1", trace)
    # Replacing the private cursor update with a different constant
    # changes neither the syntax nor the Wasm type. Replay must reject it.
    data = new.read_bytes()
    decrement = bytes([0x41, 1, 0x6b, 0x22])
    assert data.count(decrement) == 1
    new.write_bytes(data.replace(decrement, bytes([0x41, 2, 0x6b, 0x22])))
    invoke("certify", REPEAT, new, reject=True)


def immediate_exit(tmp):
    # A retry limit is not an instruction trace. The compiled price
    # recognizes that no attempt can reach the back edge.
    source = tmp / "huge.lor"
    source.write_text("""stream huge(mut array d, array a, word n) steps infer {
  repeat 0 { emit d 99; }
  repeat 1000000000 { break; }
  repeat min(n, 600000000) { break; }
  emit d n;
}
plugin huge upto 1 accept 1 publish with quota(Calls);
""")
    bill = check(tmp, source, 1, lambda n: (20, n+1), lambda _, x: [x],
                 [([], [MASK]), ([], [0])])
    assert bill["ops"] < 100 and bill["bytes"] < 400
    # Both arms must stop. A break inside another repeat has no effect
    # on the number of visits in its enclosing loop.
    both = tmp / "paths.lor"
    both.write_text("""stream paths(mut array dst, array a, word flag) steps infer {
  repeat 4294967295 {
    if flag { emit dst 4; break; }
    else { emit dst 7; break; }
  }
  repeat 3 {
    repeat 2 { break; }
    emit dst 9;
  }
  repeat 3 {
    if flag { break; }
    emit dst 0;
  }
}
plugin paths upto 2 accept 1 publish with quota(Calls);
""")
    check(tmp, both, 2, lambda n: (51, n+7),
          lambda _, flag: [4, 9, 9, 9] if flag else [7, 9, 9, 9, 0, 0, 0],
          [([], [1]), ([], [0])])


def prices(tmp):
    expect("width proof word=haveCount saved=[0, 4] per_visit=4 structural=800",
           invoke("price", REPEAT, "unpack", 100))
    fixed = invoke("growth", REPEAT, "unpack", "--fixed", "pairs", 8, "--at", 13)
    expect("proved width<=32 growth=Theta(1)", fixed)
    source = tmp / "bound.lor"
    contract = REPEAT.read_text().replace("steps infer", "budget steps 41*n + 9 width 4*n")
    source.write_text(contract)
    invoke("check", source)
    for old, new, why in [("41*n", "40*n", "pass step estimate"),
                          ("4*n", "3*n", "width estimate"),
                          ("min(count, 8)", "min(count, 9)", "pass step estimate")]:
        source.write_text(contract.replace(old, new))
        expect(why, invoke("check", source, reject=True))
    source.write_text(contract.replace("41*n", "45*n").replace("min(count, 8)", "min(count, 9)"))
    expect("width estimate", invoke("check", source, reject=True))


def main():
    with TemporaryDirectory() as path:
        tmp = Path(path)
        prices(tmp)
        count_down(tmp)
        immediate_exit(tmp)
        src = tmp / "snapshot.lor"
        src.write_text(SNAPSHOT)
        check(tmp, src, 8, lambda n: (24*n+147, 4*n+11), snapshot,
              [([1, 2, 3, MASK], [k]) for k in (0, 1, 2, 3, 4, MASK)] + [([], [2])])
        pairs = [[1, 0], [8, MASK], [], [1, 7, 2], [0, 9], [8, 0, 9, 1]]
        small = [list(xs) for n in range(5) for xs in product((0, 1, 8, 9), repeat=n)]
        check(tmp, REPEAT, 3276, lambda n: (41*n+13, 5*n), unpack,
              [(data, []) for data in pairs], small + [[8, MASK]*1638])
        edges = [v for k in (7, 14, 21, 28) for v in (2**k-1, 2**k)]
        samples = [([], []), (edges, []), ([0, 1, 624485, MASK], [])]
        for goal, cap in [("ops", ("--ops", 350000)), ("bytes", ("--bytes", 350))]:
            bill = check(tmp, VARINT, 2730, lambda n: (70*n+7, 6*n), leb128,
                         samples, [[MASK]*2730], limits=cap)
            assert bill == report(invoke("target", VARINT, "--min", goal))
            assert bill[goal] <= cap[1]
        no_fit = invoke("target", VARINT, "--ops", 350000, "--bytes", 350, reject=True)
        expect("exceeds target limits", no_fit)


if __name__ == "__main__":
    main()
