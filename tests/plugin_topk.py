"""Check exact selection, handoff and denial on fresh unsigned readings."""
from itertools import product
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory

from plugin_chain import compare, compile_checked
from plugin_meter import MASK
from plugin_readers import request_ops
from plugins import EX, NODE, engine, expect, invoke

SOURCE = EX / "topk.lor"
LIMIT = 4096
CAP = 512


def price(n):
    m = min(n, CAP)
    return 240*n + m*(11*m+16) + 2668, n + 2*m, m


def answer(xs, k):
    return sorted(xs, reverse=True)[:k] if k <= CAP else None


def accesses(xs, out):
    if not out:
        return [], []
    readers = [(0, 4*i) for i in range(len(xs))]
    k = len(out)
    reads = readers * 32
    writes = [4*(LIMIT+i) for i in range(k)]
    changed = 0
    for src, x in zip(readers, xs):
        reads.append(src)
        if x > out[-1]:
            address = 4*(LIMIT+changed)
            reads.append((-1, address))
            writes.append(address)
            changed += 1
    assert changed < k
    # The consumer reads the candidate array for its outer loop and
    # scans that same prefix for all copies of each new cap.
    middle = [(1, 4*i) for i in range(k)]
    for i in range(k):
        reads.append(middle[i])
        reads.extend(middle)
        writes.append(4*(2*LIMIT+i))
    return reads, writes


def small(tmp):
    wasm = tmp / "select.wasm"
    meter, bill = compile_checked(SOURCE, wasm, 1, 1, 6, LIMIT, LIMIT, ("--pages", 1, "--ops", 10_000_000))
    cap = request_ops(SOURCE, wasm, [LIMIT])
    assert cap == bill["ops"] < 10_000_000
    invoke("certify", SOURCE, wasm, "--ops", cap)
    expect("exceeds target limits", invoke("certify", SOURCE, wasm, "--ops", cap-1, reject=True))
    rows, replies = [], []

    def check(xs, k, full=False):
        out = answer(xs, k)
        reads, writes = accesses(xs, out)
        for r, seen in compare(SOURCE, wasm, (), meter, bill, rows, replies, [xs], [k],
                               price(len(xs)), out, pending=True, full=full, trace=full):
            assert seen == reads and r.stores == len(writes)
        if meter and full:
            actual = []
            steps, cells, _ = price(len(xs))
            meter.run(xs, [len(xs), steps, cells, 1, 1, k], writes=actual, pending=True)
            assert actual == writes

    for xs, k in [([MASK, 0, 2, 2], 3), ([8, 12, 8], 5), ([9, 9, 9, 9], 2),
                  ([], 512), ([1], 0), ([1], 513), ([0, 1], MASK)]:
        check(xs, k, True)
    for n in range(4):
        for values in product((0, 1 << 31, MASK), repeat=n):
            for k in range(n+2):
                check(list(values), k)
    if NODE:
        assert engine(wasm, rows) == replies
    print(f"Checked {len(rows)} selection requests, grants and handoffs")
    return wasm


def large(wasm):
    rng = Random(301)
    rows, replies = [], []
    for n in (4096, 4097, 1, 0, 511, 512, 513, 4096, 4):
        xs = [rng.choice((0, 1, MASK, rng.getrandbits(32))) for _ in range(n)]
        steps, cells, _ = price(n)
        assert n > LIMIT or steps <= 4_000_000 and cells <= 5120
        for k in (512, 511, 257, 1, 0, 513, MASK):
            for ack in (True, False):
                out = answer(xs, k) if n <= LIMIT else None
                status = 0 if n > LIMIT else 1 if out is None else 4 if ack else 3
                spent = int(out is not None)
                rows.append((xs, [steps, cells, 1, 2, k], ack))
                replies.append(dict(status=status, sent=out, spent=spent, remaining=2-spent))
    assert engine(wasm, rows) == replies
    print(f"Checked {len(rows)} large and reused-memory selections")


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        path = small(Path(folder))
        if NODE:
            large(path)
