"""Post hoc endpoint control. Keep it separate from the interior-peak test."""
import argparse
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from replay import HERE, ROOT, groups, observe, predict, ranges


def control(compiler, cxx):
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "case.lor"
        results = {"short": [], "patterned": []}
        for kind, bits in groups():
            bills = [cost for _, cost in predict(compiler, path, bits)]
            endpoints = min(bills[0], bills[-1])
            group = "short" if kind == "small" else "patterned"
            results[group].append((endpoints, min(bills)))
            if min(bills) < endpoints:
                print("interior optimum", bits, ranges(bills))
        for label, data in results.items():
            print(label, len(data), "strict improvements", sum(y < x for x, y in data),
                  "total moves for endpoints and any grant", [sum(xs) for xs in zip(*data)])

        # Deliberately magnify a known exception. This is a constructed case.
        bits = "".join(c * 512 for c in "01110001")
        predicted = predict(compiler, path, bits)
        executable = Path(tmp) / "measure"
        for opt in ["-O2", "-O0"]:
            subprocess.run([cxx, "-std=c++20", opt, "-fno-assume-sane-operators-new-delete",
                            "-Wall", "-Wextra", "-Werror", "-pedantic",
                            HERE / "measure.cpp", "-o", executable], check=True)
            observe(executable, bits, predicted)
        print("scaled exception", ranges([cost for _, cost in predicted]))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lorenz", type=Path, default=ROOT / ".lake/build/bin/lorenz")
    parser.add_argument("--cxx", default="g++")
    args = parser.parse_args()
    control(args.lorenz.resolve(), args.cxx)
