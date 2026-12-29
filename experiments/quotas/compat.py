"""Compare two Lorenz executables on the frozen, pre-quota source corpus."""

import argparse
from collections import Counter
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
REV = "f4a1db4307b5fb6f75670c25ff15f9517c2577f7"


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def corpus(folder):
    """Load only Lorenz sources. Preserve relative paths used by imports."""
    for entry in git("ls-tree", "-r", "-z", "--name-only", REV).decode().split("\0"):
        path = Path(entry)
        if path.suffix in {".v", ".vlib"}:
            dst = folder / path
            dst.parent.mkdir(parents=True, exist_ok=True)
            dst.write_bytes(git("show", f"{REV}:{path}"))
            yield path


def commands(path):
    yield ["check", path]
    if path.suffix == ".vlib":
        yield ["interface", path]
        return
    yield ["portable", path]
    yield ["explore", path, 0]
    yield ["funding", path, 65536]
    yield ["require", path, 10000000, 128]
    for cmd in ["run", "trace", "verify"]:
        yield [cmd, path, 10000000, 65536, 128]


def observe(binary, args, cwd):
    result = subprocess.run([binary, *map(str, args)], cwd=cwd, capture_output=True, timeout=15)
    if result.returncode not in (0, 1):
        raise RuntimeError(f"unexpected exit {result.returncode} for {args}")
    return result.returncode, result.stdout, result.stderr


def check_prices(old, new, path, interface, folder, count):
    """Only one change is expected. Linked costs can reuse the published proof."""
    for name in re.findall(rb"^proc ([^(\s]+)\(", interface, re.M):
        for n in (0, 1, 8, 64):
            args = ["price", path, name.decode(), n]
            prefix, before, error = observe(old, args, folder)
            if prefix != 0 or error:
                raise RuntimeError(f"baseline could not price {args}")
            lines = before.splitlines()
            if len(lines) == 1:
                # Very large bodies only have public prices.
                expected = before
            else:
                public, linked = lines
                price = rb"steps<=(\d+) cells<=(\d+) frames<=(\d+)"
                top = tuple(map(int, re.search(price, public).groups()))
                raw = tuple(map(int, re.fullmatch(b"linked " + price, linked).groups()))
                best = tuple(map(min, top, raw))
                expected = public + b"\nlinked steps<=%d cells<=%d frames<=%d\n" % best
            got = observe(new, args, folder)
            if got != (0, expected, b""):
                print("Unexpected price", *args, "expected", expected, "got", got)
                count["different"] += 1
            elif expected != before:
                count["better"] += 1
            else:
                count["same"] += 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", type=Path, help=f"Lorenz executable built from {REV[:7]}")
    parser.add_argument("candidate", type=Path, nargs="?", default=ROOT / ".lake/build/bin/lorenz")
    opts = parser.parse_args()
    old, new = opts.baseline.resolve(), opts.candidate.resolve()
    if old.samefile(new):
        parser.error("provide two distinct executables")
    counts, prices = Counter(), Counter()
    changes = 0
    with TemporaryDirectory() as folder:
        files = list(corpus(Path(folder)))
        for path in files:
            for args in commands(path):
                a = observe(old, args, folder)
                b = observe(new, args, folder)
                counts[a[0]] += 1
                if a != b:
                    print("Changed", *args)
                    print("Baseline", repr(a)[:300])
                    print("Candidate", repr(b)[:300])
                    changes += 1
                if args[0] == "interface" and a[0] == 0:
                    check_prices(old, new, path, a[1], folder, prices)
    print(f"{len(files)} files, {counts[0]} successes, {counts[1]} rejections, {changes} differences")
    print(f"{sum(prices.values())} procedure prices, {prices['same']} unchanged, "
          f"{prices['better']} improved, {prices['different']} unexpected")
    return int(changes > 0 or prices['different'] > 0 or not prices)


if __name__ == "__main__":
    raise SystemExit(main())
