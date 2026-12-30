"""Compare checked indexing with a scan for each requested position."""
from itertools import product
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2] / "tests"))
from plugin_lookup import GATHER
from plugin_meter import MASK, Module
from plugin_readers import request_ops, wire
from plugins import engine, expect, invoke, report

SCAN = HERE / "scan.lor"


def examples():
    # Two different values at the same position. Empty input is valid
    # exactly when there are no requests. The largest index always misses.
    for table in ([], [0], [0, MASK, 2], [7, 8, 9]):
        for count in range(5):
            for keys in product([0, 1, 2, 3, MASK], repeat=count):
                yield table, keys


def requests():
    yield "sample", [35, 17, 42, 3], [2, 0, 2]
    yield "empty", [], [MASK]*64
    for n in (16, 64, 256, 4096):
        for label, i in [("first", 0), ("last", n-1), ("miss", n)]:
            yield f"{label}-{n}", list(range(n)), [i]*n


def main():
    with TemporaryDirectory() as tmp:
        plans = []
        narrow = Path(tmp) / "exit.lor"
        narrow.write_text(SCAN.read_text().replace("width len(indexes)*len(table)", "width len(indexes)"))
        for src in [SCAN, narrow, GATHER]:
            wasm = Path(tmp) / (src.stem + ".wasm")
            out = invoke("compile", src, wasm, "--baseline")
            assert invoke("certify", src, wasm) == out
            assert report(out)["pages"] == (1025 if src == SCAN else 1)
            plans.append((src, wasm, Module(wasm.read_bytes()), report(out)))
        for src, wasm, meter, bill in plans:
            print(src.name, bill)
            rows, answers = [], []

            def add(table, keys, label=None):
                t, n = len(table), len(keys)
                work = 6*n+11 if src == GATHER else 14*t*n+9*n+11
                width = t*n if src == SCAN else n
                args = [work, t+n+width, 1, 1]
                inputs = [table, keys]
                rows.append([inputs, args, True])
                hits = [table[i] for i in keys if i < t]
                valid = len(hits) == n
                sent, status = (hits, 4) if valid else (None, 1)
                answers.append(dict(status=status, sent=sent, spent=int(valid), remaining=int(not valid)))
                if label is None:
                    return
                price = invoke("price", src, t, n)
                expect(f"steps<={work} cells<={args[1]} frames<=1", price)
                # Run all inputs in Node. Only replay the affordable cases
                # statement by statement in the two reference interpreters.
                if work > 1_000_000:
                    return
                text = invoke("trace", src, "--wasm", wasm, *wire(inputs), *args)
                loads = n + (len(hits) if src == GATHER else sum(min(i+1, t) for i in keys))
                cap = request_ops(src, wasm, [t, n])
                r = meter.run(inputs, [t, *args, n], limit=cap)
                assert (r.status, r.sent, r.loads, r.stores) == (status, sent, loads, len(hits))
                expect(f"status={status} ", text)
                expect(f"ops={r.ops} stack={r.stack} control={r.control}", text)
                used, cells = map(int, re.search(r"work=(\d+) cells=(\d+) frames=1", text).groups())
                assert used <= work and cells == t+n+len(hits) <= args[1]
                print(label, work, args[1], used, cells, r.ops, r.loads)

            for table, keys in examples():
                add(table, keys)
            for label, table, keys in requests():
                add(table, keys, label)
            assert engine(wasm, rows) == answers
            print(len(rows), "requests agreed")


if __name__ == "__main__":
    main()
