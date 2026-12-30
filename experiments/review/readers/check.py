"""Compare framing, uniform prices and per-reader prices on the same payouts."""
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2] / "tests"))
from plugin_meter import Module, MASK
from plugin_readers import LENGTHS, PAYOUT, SWAP, payout, payout_price, request_ops, wire
from plugins import engine, invoke, report

TARGETS = [("frame", HERE / "framed.lor", ()),
           ("separate", PAYOUT, ()),
           ("once", PAYOUT, SWAP),
           ("lengths", LENGTHS, ()),
           ("lengths-once", LENGTHS, SWAP)]


def cases():
    yield "sample", [501, 2500, 733, 1200, 501, 700], [501, 3200, 733, 1200], 4400
    for count, rows in ((2, 64), (32, 1), (32, 32)):
        ids = [i % rows for i in range(count)]
        payments = [v for key in ids for v in (key, 1)]
        policy = [v for i in range(rows) for v in (i, 100)]
        yield f"{count}/{rows}", payments, policy, count
    yield "last", [31, 1] * 32, [x for i in range(32) for x in (i, 32)], 32
    yield "denied_id", [MASK-1, 5], [0, 10], 5
    yield "overflow", [0, MASK, 0, 1], [0, MASK], 0


def fresh():
    # Same batch and policy lengths can give different outputs. Include
    # duplicate caps in both orders, empty input, and all word boundaries.
    values = [0, 1, 2, MASK]
    for a, b, x, y, cap in product(values, repeat=5):
        batch = [a, x, b, y]
        policy = [a, cap, b, y]
        yield batch, policy, (x + y) & MASK
        yield batch, policy[2:] + policy[:2], (x + y) & MASK
    yield [], [], 0
    yield [1, 5], [], 5
    yield [1, 5], [1], 5
    yield [2], [2, 1], 0


def main():
    with TemporaryDirectory() as folder:
        plans = []
        for name, source, extra in TARGETS:
            wasm = Path(folder) / (name + ".wasm")
            target = invoke("compile", source, wasm, "--baseline", *extra)
            assert invoke("certify", source, wasm, *extra) == target
            plans.append((wasm, report(target), Module(wasm.read_bytes())))
        # All binaries are fixed before generating the runtime requests.
        uniform = {}
        print("case provider steps cells work borrowed ops loads stores ceiling")
        for (name, source, extra), (wasm, bill, meter) in zip(TARGETS, plans, strict=True):
            rows, answers = [], []
            def add(batch, policy, total, label=None):
                b, p = len(batch), len(policy)
                if name == "frame":
                    arrays, words = [batch + policy], [b, total]
                    n = b+p
                    steps, cells = 25*n*n+39*n+35, 2*n
                    host_input = arrays[0]
                else:
                    arrays, words = [batch, policy], [total]
                    steps, cells = payout_price(source, b, p)
                    host_input = arrays
                want = payout(batch, policy, total)
                status = 1 if want is None else 4
                budget = [steps, cells, 1, 1, *words]
                rows.append([host_input, budget, True])
                answers.append(dict(status=status, sent=want, spent=int(status == 4),
                                    remaining=int(status == 1)))
                if label is None:
                    return
                lengths = list(map(len, arrays))
                price = invoke("price", source, *lengths, *extra)
                assert f"steps<={steps} cells<={cells} frames<=1" in price, price
                raw = [lengths[0], *budget[:4], *lengths[1:], *words]
                ceiling = request_ops(source, wasm, lengths, extra)
                result = meter.run(host_input, raw, limit=ceiling)
                assert (result.status, result.sent) == (status, want)
                text = invoke("trace", source, "--wasm", wasm, *wire(arrays), *budget, *extra)
                assert f"ops={result.ops} stack={result.stack} control={result.control}" in text
                work, used = map(int, re.search(r"work=(\d+) cells=(\d+) frames=1", text).groups())
                assert work <= steps and used <= cells
                # Changing a price can change the guest gate's instruction
                # count. The same provider must do the same work after it.
                actual = work, used, result.loads, result.stores
                if source == PAYOUT:
                    uniform[label, extra] = steps, cells, actual
                if source == LENGTHS:
                    old_steps, old_cells, before = uniform[label, extra]
                    assert actual == before
                    saved = 10*b*(b-p) if b >= p else (p-b)*(31*p + 21*b + 37)
                    assert old_steps - steps == saved
                    assert old_cells - cells == max(p-b, 0)
                print(label, name, steps, cells, work, used, result.ops, result.loads, result.stores, ceiling)

            for label, *params in cases():
                add(*params, label)
            for params in fresh():
                add(*params)
            assert engine(wasm, rows) == answers
            print(name, "engine requests", len(rows))


if __name__ == "__main__":
    main()
