"""Against fixed source families, test last-use allocation and byte validation.

Run from the repository root. Use --previous for the default decisions
of a saved pre-reuse checker, independently of today's --baseline.
"""
from argparse import ArgumentParser
from itertools import product
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path("experiments/compiler").resolve()))
import study
import wasm
from wasm_limits import GET, SET, kernel, leb


def before(cli, src, name):
    run = subprocess.run([cli, "target", src, "--word", name], text=True,
                         capture_output=True, check=True, timeout=30)
    return wasm.price(run.stdout)


def fixtures(root, previous):
    """Retain the fixed helper population from the original compiler study."""
    for src, name, _, _ in study.helpers(root):
        new = wasm.price(wasm.call("target", src, "--word", name))
        old = before(previous, src, name)
        print(f"{name:15} locals {old['locals']:3} -> {new['locals']:3}  "
              f"bytes {old['bytes']:4} -> {new['bytes']:4}  ops {old['ops']:3} -> {new['ops']:3}")
        yield old, new


def source(n, live):
    args = "word x, word z" if live else "word x"
    step = "y * y + z" if live else "y * y"
    end = "y + x" if live else "y"
    return f"""fn grow({args}) returns word steps infer {{
  let y = x;
  repeat {n} {{ set y = {step}; }}
  return {end};
}}"""


def independent(n, live, changed):
    """The control either reads a lost argument or changes the last multiply."""
    x, z = GET + leb(0), GET + leb(1)
    if not live:
        sq = x + x + b"\x6c"
        op = b"\x6a" if changed else b"\x6c"
        return kernel((sq + SET + leb(0)) * (n - 1) + x + x + op)
    index = 0 if changed else 2
    read = GET + leb(index)

    def assign(y):
        return y + y + b"\x6c" + z + b"\x6a" + SET + leb(index)

    return kernel(assign(x) + assign(read) * (n - 1) + read + x + b"\x6a",
                  arity=2, stores=0 if changed else 1)


def evaluate(n, x, z=None):
    r = x
    for _ in range(n):
        r = (r*r + (z or 0)) & wasm.MAX
    return str((r + (x if z is not None else 0)) & wasm.MAX)


def sweep(root, previous, live):
    src, raw = root / "power.lorlib", root / "other.wasm"
    word = ("--word", "grow")
    cases = list(product([0, 1, 2, 3, 83, 2**31, wasm.MAX], repeat=2 if live else 1))
    for n in range(12, 129):
        src.write_text(source(n, live))
        compiled = root / f"grow-{live}-{n}.wasm"
        old = wasm.price(wasm.call("target", src, *word, "--baseline"))
        if previous:
            assert before(previous, src, "grow") == old, (n, live)
        limit = 3 if live else 1
        new = wasm.price(wasm.call("compile", src, compiled, *word, "--locals", limit))
        assert old["locals"] == n + (2 if live else 0)
        assert new["locals"] == limit and new["bytes"] <= old["bytes"]
        assert old["ops"] == new["ops"] == (6*n + 4 if live else 4*n)
        assert old["stack"] == new["stack"] == 2
        raw.write_bytes(independent(n, live, False))
        alt = wasm.price(wasm.call("certify", src, raw, *word))
        assert alt == new, (n, alt, new)
        expected = [evaluate(n, *xs) for xs in cases]
        if wasm.NODE:
            assert wasm.engine(compiled, cases) == expected
            if compiled.read_bytes() != raw.read_bytes():
                assert wasm.engine(raw, cases) == expected
        raw.write_bytes(independent(n, live, True))
        wasm.call("certify", src, raw, *word, error="cannot prove")
        if wasm.NODE and n in (12, 32, 128):
            assert wasm.engine(raw, cases) != expected
        yield old, new


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--previous", type=Path, help="saved executable from 9a71252")
    parser.add_argument("--lorenz", type=Path, default=wasm.LORENZ)
    args = parser.parse_args()
    if not __debug__:
        parser.error("this experiment requires Python assertions")
    wasm.LORENZ = args.lorenz.resolve()
    with TemporaryDirectory() as temp:
        root = Path(temp)
        if args.previous:
            rows = list(fixtures(root, args.previous))
            print(f"Fewer locals on {sum(b['locals'] < a['locals'] for a,b in rows)}/{len(rows)} "
                  f"fixtures, more on {sum(b['locals'] > a['locals'] for a,b in rows)}")
        for live in (False, True):
            rows = list(sweep(root, args.previous, live))
            print("Preserve inputs" if live else "Square", len(rows), "validated and mutated pairs")
            print("128 visits", *rows[-1])
    print("Node comparisons", "enabled" if wasm.NODE else "skipped")


if __name__ == "__main__":
    main()
