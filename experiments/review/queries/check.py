"""Compare three implementations of a batch of inclusive range counts."""
import argparse
import json
from pathlib import Path
from random import Random
import re
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "tests"))
import source
from plugin_meter import MASK
from plugin_readers import compare_meter, compile_checked, wire
from plugins import NODE, WABT, engine, expect, invoke, report

PROGRAMS = {
    "library": ROOT / "examples/plugins/ranges.lor",
    "manual": HERE / "ranges-manual.lor",
    "scan": HERE / "ranges-scan.lor",
}


def cases():
    yield "empty", [[], [], []]
    yield "sample", [[1, 7, 7, 9], [7, 9, 0, 10], [7, 0, 7, MASK]]
    times = list(range(1, 129))
    yield "no-pairs", [times, [], []]
    yield "early", [times, [0]*128, [0]*128]
    yield "late", [times, [0]*128, [MASK]*128]

    rng = Random(421)
    for label, n, pairs in [("many", 1, 4096), ("few", 4096, 4), ("full", 4096, 4096)]:
        # Share keys across endpoints and timestamps so ties are common.
        keys = [0, 1 << 31, MASK] + [rng.getrandbits(32) for _ in range(512)]
        times = sorted(rng.choices(keys, k=n))
        lows = rng.choices(keys, k=pairs)
        highs = rng.choices(keys, k=pairs)
        yield label, [times, lows, highs]
    yield "unsorted", [[0, MASK, 1], [0], [1]]
    yield "unpaired", [[0, 1], [1, 0], [MASK]]


def oracle(times, lows, highs):
    if times != sorted(times) or len(lows) != len(highs):
        return None
    return [sum(a <= t <= b for t in times) for a, b in zip(lows, highs)]


def quote(name, wasm, lengths):
    n, low, high = lengths
    p = min(low, high)
    steps = 10*n + {"library": p*(8*n.bit_length() + 36) + 16,
                    "manual": p*623 + 16, "scan": p*(14*n + 7) + 14}[name]
    cells = n + low + high + p
    q = json.loads(invoke("certify", PROGRAMS[name], wasm, "--lengths",
                          ",".join(map(str, lengths)), "--quote-json"))
    assert q["source"] == dict(steps=steps, cells=cells, frames=1, calls=1)
    return [steps, cells, 1, 1], q["guest"]["ops"]


def compare(name, wasm, meter, bill, samples):
    rows, answers = [], []
    for label, inputs, sent in samples:
        lengths = list(map(len, inputs))
        args, cap = quote(name, wasm, lengths)
        steps, cells = args[:2]
        assert cap <= bill["ops"]
        valid = int(sent is not None)
        status = 4 if valid else 1
        rows.append((inputs, args, True))
        answers.append(dict(status=status, sent=sent, spent=valid, remaining=1-valid))
        for i in (0, 1):
            if args[i]:
                short = args.copy()
                short[i] -= 1
                rows.append((inputs, short, True))
                answers.append(dict(status=0, sent=None, spent=0, remaining=1))

        used = ops = "-"
        # The full scan is checked in Node only. Replay the smaller traces
        # independently on WABT's listing when wasm2wat is installed.
        if steps <= 3_000_000:
            text = invoke("trace", PROGRAMS[name], "--wasm", wasm, *wire(inputs), *args)
            payload = json.dumps(sent, separators=(",", ":")) if valid else "none"
            expect(f"status={status} sent={payload} ", text)
            used, peak = map(int, re.search(r"work=(\d+) cells=(\d+) frames=1", text).groups())
            ops = report(text)["ops"]
            assert used <= steps and peak == cells and ops <= cap
            if ops <= 500_000:
                compare_meter(meter, bill, inputs, args, True, status, sent, text)
        print(label, name, *lengths, f"{used}/{steps}", cells, f"{ops}/{cap}")
    assert engine(wasm, rows) == answers, name
    print(name, len(rows), "Node calls agreed,", bill["bytes"], "bytes")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lorenz", type=Path, default=ROOT / ".lake/build/bin/lorenz")
    source.CLI = parser.parse_args().lorenz.resolve()
    if not NODE:
        parser.error("Node is required to run all three modules")
    with TemporaryDirectory() as tmp:
        builds = []
        for name, src in PROGRAMS.items():
            wasm = Path(tmp) / f"{name}.wasm"
            builds.append((name, wasm, *compile_checked(src, wasm, 3, limit=4096)))
        samples = [(label, xs, oracle(*xs)) for label, xs in cases()]
        print(f"case program times lows highs steps/price cells ops/ceiling (WABT={bool(WABT)})")
        for build in builds:
            compare(*build, samples)


if __name__ == "__main__":
    main()
