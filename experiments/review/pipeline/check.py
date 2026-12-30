"""Compare host chaining with one specialized plugin, using the same raw requests."""
import json
from pathlib import Path
import random
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2] / "tests"))
from plugin_readers import LENGTHS, ORIGINAL, REPLACEMENT, batches, payout, payout_price, wire as args
from plugins import BASE, ENTRY, FAST, NODE, expect, invoke, report, wire


def decode(xs):
    if xs[-2:] != [0, 1]:
        return None
    it = iter(xs[:-2])
    result = []
    for x in it:
        if not x and next(it, None) != 0:
            return None
        result.append(x)
    return result


def examples():
    unique = [x for i in range(1, 21) for x in (i, 1)]
    yield wire([0, 1]*20), [0, 20], 20
    for tail in ([], [0], [9]):
        yield wire(unique) + tail, unique, 20


def requests():
    yield from examples()
    for xs, policy, control in batches():
        yield wire(xs), policy, control
    rng = random.Random(769)
    for _ in range(256):
        xs = [v for _ in range(rng.randrange(1, 15))
              for v in (rng.randrange(5), rng.randrange(1, 101))]
        due = sum(xs[1::2])
        policy = [v for i in range(5) for v in (i, due)]
        raw = wire(xs)
        yield raw, policy, due
        yield raw, policy, due - 1
        yield raw + [0], policy, due
        yield raw[:-2] + [0, 9, 0, 1], policy, due

    sample = wire([0, 3, 4, 7, 0, 2])
    for i in range(len(sample) + 1):
        yield sample[:i], [0, 5, 4, 7], 12
    full = wire([1, 1] * 255)
    table = [0, 0] * 255 + [1, 255]
    yield full, table, 255
    yield full, table + [2], 255
    yield [0] + full, table, 255


def cases():
    for raw, policy, control in requests():
        yield raw, policy, control, 2, False, None
    # Include a good request, bad cap, bad terminator and empty report.
    for raw, policy, control in [(wire([2, 4, 2, 2]), [2, 6], 6),
                                 (wire([2, 4, 2, 2]), [2, 5], 6),
                                 ([2, 4, 0], [2, 6], 4), (wire([]), [], 0)]:
        for credits in (0, 1, 2):
            for occupied in (True, False):
                yield raw, policy, control, credits, occupied, None
        for short in range(3):
            yield raw, policy, control, 2, False, short


def price(n, p, chain):
    if chain:
        steps, cells = payout_price(LENGTHS, n, p)
        return [8*n + 11 + steps, max(2*n, cells), 1]
    return [19*n*n + 8*n*p + 65*n + 31, 2*n + p, 1]


def oracle(case, chain):
    raw, policy, control, credits, occupied, short = case
    n, p = len(raw), len(policy)
    grant = price(n, p, chain)
    reads, events = [0, 0], []
    effect = "old" if occupied else None
    if short is not None:
        grant[short] -= 1
    if short is not None or max(n, p) > 512:
        return [grant, 0, 0, reads, events, effect]

    batch = decode(raw)
    reads = [n, 0 if chain else p]
    if batch is None:
        status = 1
    elif chain and not credits:
        status = 2
    else:
        if chain:
            events.append(["batch", batch])
            reads[1] = p
        result = payout(batch, policy, control)
        if result is None:
            status = 1
        elif credits == len(events):
            status = 2
        else:
            events.append(["report", result])
            status = 3 if occupied else 4
            if not occupied:
                effect = result
    return [grant, status, len(events), reads, events, effect]


def build(tmp, source, swap=()):
    name = swap[-1].stem if swap else source.stem
    if swap:
        expect("identical admission gates", invoke("relink", source, *swap[1:]))
    wasm = tmp / (name + ".wasm")
    text = invoke("compile", source, wasm, *swap)
    assert text == invoke("certify", source, wasm, *swap)
    bill = report(text)
    assert bill["pages"] == 1
    print(name, "bytes", bill["bytes"], "ops cap", bill["ops"])
    for n, p in [(0, 0), (6, 2), (4, 512), (512, 512)]:
        if source == ENTRY:
            lengths, grant = [n], [8*n + 11, 2*n]
        else:
            lengths = [n, p]
            grant = payout_price(source, n, p) if source == LENGTHS else price(n, p, False)[:2]
        expect(f"steps<={grant[0]} cells<={grant[1]} frames<=1", invoke("price", source, *lengths, *swap))
    return wasm


def run(tmp, data, *modules):
    answers = [oracle(case, len(modules) == 2) for case in data]
    rows = [[*case[:5], answer[0]] for case, answer in zip(data, answers)]
    result = subprocess.run([NODE, HERE / "chain.mjs", tmp / "report", *modules],
                            input=json.dumps(rows), text=True, capture_output=True, timeout=30)
    assert result.returncode == 0, result.stderr
    actual = json.loads(result.stdout)
    assert len(actual) == len(data)
    for case, row, expected in zip(data, actual, answers):
        assert row == expected[1:], (modules, case, row, expected)


def profiles():
    # Guest operations exclude copying, callbacks, file I/O and other host code.
    def ops(source, arrays, grant, *extra):
        text = invoke("trace", source, *args(arrays), *grant, 1, *extra)
        return int(re.search(r"ops=(\d+)", text)[1])

    print("input n p | steps chain, after decoding, fused | guest ops original, swapped, fused")
    for label, (raw, table, control) in zip(["repeated", "unique", "tail-0", "tail-9"], examples()):
        n, p = len(raw), len(table)
        batch = decode(raw)
        dec = [8*n + 11, 2*n, 1]
        chain, fused = price(n, p, True), price(n, p, False)
        after = None if batch is None else dec[0] + payout_price(LENGTHS, len(batch), p)[0]
        counts = []
        for left, right in [((), ()), (("--replace", BASE, FAST), ("--replace", ORIGINAL, REPLACEMENT))]:
            work = ops(ENTRY, [raw], dec, *left)
            if batch is not None:
                work += ops(LENGTHS, [batch, table], [*payout_price(LENGTHS, n, p), 1], control, *right)
            counts.append(work)
        print(label, n, p, "|", chain[0], after, fused[0], "|", *counts,
              ops(HERE / "fused.lor", [raw, table], fused, control))


def main(tmp):
    decoders = [build(tmp, ENTRY, opt) for opt in [(), ("--replace", BASE, FAST)]]
    payments = [build(tmp, LENGTHS, opt) for opt in [(), ("--replace", ORIGINAL, REPLACEMENT)]]
    fused = build(tmp, HERE / "fused.lor")
    data = list(cases())
    for start in decoders:
        for finish in payments:
            run(tmp, data, start, finish)
    run(tmp, data, fused)
    print(len(data), "requests each for four host chains and one fused plugin")
    profiles()


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        main(Path(directory))
