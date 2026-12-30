"""Compare compiled zip and merge to an independent traversal and memory trace."""
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

from plugin_chain import compare, compile_checked as compile_chain
from plugin_meter import MASK
from plugin_readers import compile_checked, request_ops
from plugins import EX, NODE, check_instructions, engine, expect, invoke

NESTED = """stream walk(mut array d, array a, array b) steps infer {
  let flip = 0;
  for u in a, v in b {
    for x in a, y in b prefer (x <= y) != flip as x {
      set flip = 1 - flip;
      emit d x;
      if x == u { break; }
    }
    finish d v;
    if v == 9 { break; }
  }
  for t in b, h in b { emit d t + h; }
}
plugin walk upto 16 accept 1 publish with quota(Calls);
"""


def merge(a, b, reads, out, flip=False, stop=None):
    i = j = 0
    while i < len(a) or j < len(b):
        if i < len(a):
            reads.append((0, 4*i))
        if j < len(b):
            reads.append((1, 4*j))
        if j == len(b) or (i < len(a) and ((a[i] <= b[j]) != flip)):
            out.append(a[i])
            i += 1
        else:
            out.append(b[j])
            j += 1
        if stop is not None:
            flip = not flip
            if out[-1] == stop:
                break
    return flip


def oracle(name, a, b):
    n = max(len(a), len(b))
    total = len(a) + len(b)
    reads, out = [], []
    if name == "merge":
        merge(a, b, reads, out)
        return (14*n+7, total+2*n, None), reads, out
    if name.startswith("interleave"):
        if name == "interleave-lengths":
            n = min(len(a), len(b))
        for i, (l, r) in enumerate(zip(a, b)):
            reads.extend([(0, 4*i), (1, 4*i)])
            out.extend([l, r])
        return (6*n+7, total+2*n, None), reads, out
    # The merge item reuses the comparator's left name. The comparison
    # observes mutable state, which survives an inner break and a rollback.
    flip = False
    for i, (u, v) in enumerate(zip(a, b)):
        reads.extend([(0, 4*i), (1, 4*i)])
        start = len(out)
        flip = merge(a, b, reads, out, flip, u)
        if not v:
            del out[start:]
        if v == 9:
            break
    for j, w in enumerate(b):
        reads.extend([(1, 4*j)] * 2)
        out.append((w+w) & MASK)
    return (36*n*n+13*n+10, total+2*n*n+n, None), reads, out


def run(src, tmp, extra=()):
    name = src.stem
    limit = 16 if name == "nested" else 4096
    wasm = tmp / (name + ("-swap" if extra else "") + ".wasm")
    meter, bill = compile_checked(src, wasm, 2, extra, limit)
    rows, replies = [], []

    def check(a, b, trace=False):
        price, expected, payload = oracle(name, a, b)
        for r, reads in compare(src, wasm, extra, meter, bill, rows, replies, [a, b], [],
                                price, payload, full=trace, trace=trace):
            assert reads == expected
            assert r.stores == len(payload) or name == "nested"

    for a, b in [([], []), ([], [0, MASK]), ([MASK, 0], []),
                 ([0, MASK], [0, 9, MASK]), ([0, 1, 8, MASK], [0, 1]),
                 ([4, 0, 9], [0, 9, 1, MASK])]:
        check(a, b, trace=True)
    if meter or NODE:
        inputs = [list(xs) for k in range(3) for xs in product([0, 9, MASK], repeat=k)]
        for a, b in product(inputs, repeat=2):
            check(a, b)
        if limit == 4096:
            a, b = list(range(0, 8192, 2)), list(range(1, 8192, 2))
            for left, right in [(a, b), (a[:1], b), (a, b[:1])]:
                check(left, right)
    if NODE:
        assert engine(wasm, rows) == replies
    check_instructions(wasm, bill, rows, replies, meter, stride=limit)
    if name.startswith("interleave"):
        # Guest costs follow the shorter reader, whichever side runs out first.
        caps = {request_ops(src, wasm, ns, extra) for ns in ([1, 1], [1, 4096], [4096, 1])}
        assert len(caps) == 1
        assert bill["ops"] <= 160000 and bill["bytes"] <= 325
    if name == "merge":
        assert bill["ops"] <= 390000 and bill["bytes"] <= 450
        # A submitted comparator with different tie behavior cannot replay.
        data = wasm.read_bytes()
        comparator = bytes([0x20, 13, 0x20, 14, 0x4d])
        assert data.count(comparator) == 1
        wasm.write_bytes(data.replace(comparator, comparator[:-1] + bytes([0x49])))
        expect("wrong i32 binary instruction", invoke("certify", src, wasm, reject=True))
    print(f"Checked {len(rows)} {name} reader pairs and grants")


def contracts(tmp):
    lib, client = EX / "interleave.lorlib", EX / "interleave-lengths.lor"
    pair = "min(len(left),len(right))"
    alt = tmp / "alt.lorlib"
    for old, new, error in [("6*", "5*", "pass step estimate"),
                            ("2*", "1*", "width estimate"),
                            ("len(right)", "len(dst)", "expected a reader"),
                            ("len(right)", "2", "expected 'len'")]:
        alt.write_text(lib.read_text().replace(old, new))
        expect(error, invoke("check", alt, reject=True))
    for reader in ("left", "right"):
        alt.write_text(lib.read_text().replace(pair, f"len({reader})"))
        invoke("check", alt)
        # The old one-sided price covers the code but exceeds the paired contract.
        invoke("target", client, "--replace", lib, alt, reject=True)
        for n in (0, 1, 8):
            growth = invoke("growth", client, "interleave", "--fixed", reader, 2, "--at", n)
            expect(f"public width<=2*min(n,2) growth=Theta(1) n={n} value={2*min(n,2)}", growth)
        expect("public width<=0 growth=zero",
               invoke("growth", client, "interleave", "--fixed", reader, 0))

    # A paired provider is also safe behind an older, more generous client.
    pinned = tmp / "one-sided.lor"
    (tmp / lib.name).write_text(lib.read_text())
    for side, steps, cells in (("left", 13, 6), ("right", 25, 10)):
        pinned.write_text(client.read_text().replace(pair, "len(" + side + ")"))
        expect(f"steps<={steps} cells<={cells}", invoke("price", pinned, 1, 3))

    reversed_price = lib.read_text().replace(pair, "min(len(right),len(left))")
    alt.write_text(reversed_price.replace("left", "x").replace("right", "y"))
    run(client, tmp, ("--replace", lib, alt))

    nested = tmp / "product.lor"
    nested.write_text("""stream product(mut array dst, array a, array b)
    budget steps 3*(len(a)+1)*min(len(a),len(b))+1 width min(len(b),len(a))*len(a) {
  for x in b, y in a { for z in a { emit dst z; } }
}
plugin product upto 16 accept 1 publish with quota(Calls);
""")
    expect("steps<=19 cells<=7", invoke("price", nested, 3, 1))
    expect("steps<=7 cells<=3", invoke("price", nested, 3, 0))


def composed(tmp):
    # The second price must use the first width, even when that width is zero.
    lib = EX / "interleave.lorlib"
    (tmp / lib.name).write_text(lib.read_text())
    src, wasm = tmp / "twice.lor", tmp / "twice.wasm"
    src.write_text("""use "interleave.lorlib";
plugin interleave upto 1024 accept 1 then interleave accept 1 publish with quota(Calls);
""")
    meter, bill = compile_chain(src, wasm, 3, 2, 7, 1024, 2048)
    rows, replies = [], []
    for a, b, c in [([1, 2, 3], [9], [5, 6, 7]), ([1], [], [9]), ([1, 2], [3, 4], [5])]:
        first = [v for pair in zip(a, b) for v in pair]
        out = [v for pair in zip(first, c) for v in pair]
        price = (3*(len(first)+len(out))+12, sum(map(len, (a, b, c, first, out))), len(first))
        for r, _ in compare(src, wasm, (), meter, bill, rows, replies, [a, b, c], [], price, out):
            assert r.stores == len(first) + len(out)
    if NODE:
        assert engine(wasm, rows) == replies


def main():
    with TemporaryDirectory() as directory:
        tmp = Path(directory)
        nested = tmp / "nested.lor"
        nested.write_text(NESTED)
        for src in (EX / "merge.lor", EX / "interleave.lor", EX / "interleave-lengths.lor", nested):
            run(src, tmp)
        contracts(tmp)
        composed(tmp)


if __name__ == "__main__":
    main()
