"""Compare compiled zip and merge to an independent traversal and memory trace."""
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

from plugin_chain import compare
from plugin_meter import MASK
from plugin_readers import compile_checked, request_ops
from plugins import EX, NODE, engine, expect, invoke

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
    if name == "interleave":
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


def run(src, tmp):
    name = src.stem
    limit = 16 if name == "nested" else 4096
    wasm = tmp / (name + ".wasm")
    meter, bill = compile_checked(src, wasm, 2, limit=limit)
    rows, replies = [], []

    def check(a, b, trace=False):
        price, expected, payload = oracle(name, a, b)
        for r, reads in compare(src, wasm, (), meter, bill, rows, replies, [a, b], [],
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
    if name == "interleave":
        # Guest costs follow the shorter reader, whichever side runs out first.
        cap = request_ops(src, wasm, [1, 1])
        assert cap == request_ops(src, wasm, [1, 4096]) == request_ops(src, wasm, [4096, 1])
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


def main():
    with TemporaryDirectory() as directory:
        tmp = Path(directory)
        nested = tmp / "nested.lor"
        nested.write_text(NESTED)
        for src in (EX / "merge.lor", EX / "interleave.lor", nested):
            run(src, tmp)


if __name__ == "__main__":
    main()
