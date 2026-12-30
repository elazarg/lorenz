"""Measure CLI replay on skewed access patterns, including process startup."""
import argparse
from pathlib import Path
from statistics import median
import subprocess
import time

ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / "examples/plugins/histogram.lor"


def timings(cli, index, n, runs):
    args = [str(cli), "trace", str(SOURCE), ",".join([str(index)] * n),
            str(13*n + 10), str(2*n), "1", "1"]
    times = []
    expected = [0] * n
    expected[index] = n
    payload = ("sent=[" + ",".join(map(str, expected)) + "]").encode()
    result = None
    for _ in range(runs):
        start = time.monotonic_ns()
        out = subprocess.check_output(args, timeout=30)
        times.append((time.monotonic_ns() - start)/1e6)
        assert payload in out and b"accepted status=4" in out
        assert result is None or out == result
        result = out
    return result, median(times)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lorenz", type=Path, default=ROOT / ".lake/build/bin/lorenz")
    parser.add_argument("--previous", type=Path)
    parser.add_argument("--runs", type=int, default=5)
    args = parser.parse_args()
    print("Keys  Bin    Current ms   Previous ms")
    for n in (512, 2048, 4096, 8192):
        for i in (0, n-1):
            result, elapsed = timings(args.lorenz.resolve(), i, n, args.runs)
            base = ""
            if args.previous:
                ref, t = timings(args.previous.resolve(), i, n, args.runs)
                assert ref == result
                base = f"{t:10.1f}"
            print(f"{n:4d}  {i:4d}   {elapsed:10.1f}    {base}".rstrip())


if __name__ == "__main__":
    main()
