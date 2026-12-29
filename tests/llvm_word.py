"""Differential test for the opt + llc word candidate generator.

Run from the repository root after lake build. Requires Node and WABT.
The two affine cases require full independent Lorenz validation. A second
suite also measures LLVM coverage outside the supported proof fragment.
"""
import argparse
from itertools import product
from pathlib import Path
import random
import subprocess
import sys
from tempfile import TemporaryDirectory

from wasm import MAX, NODE, LORENZ, WABT, call, engine, price

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from tools.llvm_word import _fresh_slots, lower_wasm, lower_word, propose


AFFINE = Path("examples/compiler/affine.lorlib")
FIELDS = Path("examples/compiler/fields.lorlib")
DIGITS = Path("examples/words.lor")


def run(tools, src, name, out, *flags, error=None):
    cmd = [sys.executable, "-B", "tools/llvm_word.py", src, name, out, "--lorenz", LORENZ,
           "--opt", tools.opt, "--llc", tools.llc, *map(str, flags)]
    p = subprocess.run(cmd, text=True, capture_output=True, timeout=60)
    if error is None:
        assert p.returncode == 0 and not p.stderr, (cmd, p.stderr)
        return p.stdout
    assert p.returncode == 1 and error in p.stderr, (cmd, p.returncode, p.stderr)


def samples(n):
    edges = [0, 1, 2, 3, 7, 8, 14, 15, 31, 32, 33, 64, (1 << 31) - 1, 1 << 31, MAX - 1, MAX]
    rng = random.Random(0x564C4C)
    return list(product(edges, repeat=n)) + [
        tuple(rng.getrandbits(32) for _ in range(n)) for _ in range(512)]


def solver(root, tools):
    scale, fold = root / "scale.wasm", root / "fold.wasm"
    call("target", AFFINE, "--word", "scaleEight", "--ops", 4, error="no validated candidate fits")
    call("target", AFFINE, "--word", "cancelScale", "--result", 7, error="insufficient")
    a = run(tools, AFFINE, "scaleEight", scale, "--ops", 4)
    b = run(tools, AFFINE, "cancelScale", fold, "--baseline", "--ops", 2, "--result", 7,
            "--suggest")
    assert b.endswith("ensures result == 7\nensures result <= 7\n")
    assert price(a)["ops"] == 4 and price(b)["ops"] == 2
    assert "result<=7 lorenz_steps<=14 " in b
    for path in (scale, fold):
        subprocess.run([WABT, path], check=True)
    xs = samples(1)
    assert engine(scale, xs) == [str(x * 8 & MAX) for x, in xs]
    assert engine(fold, xs) == ["7"] * len(xs)
    winner = root / "winner.wasm"
    chosen = call("compile", AFFINE, winner, "--word", "cancelScale", "--result", 7,
                  "--ops", 2, "--candidate", fold)
    assert "external-1" in chosen and winner.read_bytes() == fold.read_bytes()
    call("target", AFFINE, "--word", "cancelScale", "--candidate", fold, "--candidate", scale,
         error="external-2 rejected")
    out = root / "missing.wasm"
    run(tools, AFFINE, "scaleEight", out, "--ops", 3, error="no validated candidate fits")
    run(tools, AFFINE, "cancelScale", out, "--result", 6, error="insufficient")
    run(tools, AFFINE, "cancelScale", out, "--ops", 4, "--ops", 1, error="duplicate")
    assert not out.exists()
    saved = fold.read_bytes()
    run(tools, AFFINE, "scaleEight", fold, error="exists")
    assert saved == fold.read_bytes()

    # Feed the wrapping tool a well-formed object for the wrong function.
    # Validation must compare its final output with the requested source.
    fake = root / "wrong-llc"
    fake.write_text("#!/usr/bin/env python3\nimport sys\nsys.stdin.buffer.read()\n"
                    "sys.stdout.buffer.write(bytes.fromhex("
                    "'0061736d01000000 01060160017f017f 03020100 0a0601040041080b'))\n")
    fake.chmod(0o700)
    run(tools, AFFINE, "cancelScale", out, "--llc", fake, error="cannot prove")
    assert not out.exists()
    return 2 * len(xs)


def local_assignments():
    # Preserve the old argument on the operand stack across two writes.
    # The tee yields 15. The set replaces it with 7 for the next read.
    raw = bytes.fromhex("00 2000 410f 2200 4107 2100 2000 6a 6a 0b")
    expected = bytes.fromhex("01 02 7f 410f 2101 4107 2102 2000 2001 2002 6a 6a 0b")
    assert _fresh_slots(raw, 1) == expected
    assert _fresh_slots(expected, 1) == expected
    # An i32.const payload of 15 has the same byte as return.
    for end in ["0b", "0f 0b"]:
        assert _fresh_slots(bytes.fromhex("00 410f " + end), 0) == bytes.fromhex("00 410f 0b")


def recycled_locals():
    # Read a value derived from the old argument after overwriting parameter 0.
    from wasm_limits import kernel

    body = bytes.fromhex("2000 4102 6c 2101 2001 4101 6a 2100 2000 2001 6a")
    fresh = bytes.fromhex("2000 4102 6c 2101 2001 4101 6a 2102 2002 2001 6a")
    ir = lower_wasm(kernel(body, stores=1)).ir
    assert ir == lower_wasm(kernel(fresh, stores=2)).ir
    for code, slots in [("2000 2102 2000", 2), ("2000 2101 2000", 0),
                        ("2001 2101 2000", 1), ("2000 2100 " * 4097 + "2000", 0)]:
        try:
            lower_wasm(kernel(bytes.fromhex(code), stores=slots))
        except ValueError:
            continue
        raise AssertionError("malformed local access accepted")


def differential(root, tools):
    mixed = root / "mixed.lorlib"
    mixed.write_text("""
        fn literal() returns word steps infer { return 15; }
        fn reuse(word x, word y) returns word steps infer {
          let t = x + y;
          let u = x * y;
          return (t ^ u) + (t | u);
        }
        fn ops(word x, word y) returns word steps infer {
          let mask = (x == y) + (x != y) * 2 + (x < y) * 4 + (x >= y) * 8;
          let bound = select(!x, max(~x, -y), min(x, y));
          let pair = (x << y) | (x >> y);
          return select(x <= y, mask, bound) ^ (pair + (x > y));
        }
    """)
    count, checked = 0, 0
    for path, names in [(mixed, "literal reuse ops"),
                        (FIELDS, "lane laneNumber offset shiftWindow shiftWord quotient remainder"),
                        (DIGITS, "score pairScore")]:
        for name in names.split():
            w = lower_word(path, name)
            assert w.ir.startswith("define i32 @word(") and "alwaysinline" in w.ir
            assert w.ir == lower_wasm(w.wasm).ir
            for bad in [b"", w.wasm[:-1], w.wasm + b"\0"]:
                try:
                    lower_wasm(bad)
                except ValueError:
                    pass
                else:
                    raise AssertionError("accepted malformed input")
            before = root / f"{name}.wasm"
            after = root / f"{name}-llvm.wasm"
            before.write_bytes(w.wasm)
            after.write_bytes(propose(w, opt=tools.opt, llc=tools.llc))
            # Only test fixed sources and locally generated artifacts here.
            # Production use requires a successful lorenz certify before execution.
            subprocess.run([WABT, after], check=True)
            xs = samples(w.arity) if w.arity else [()]
            assert engine(after, xs) == engine(before, xs), name
            count += len(xs)
            check = subprocess.run([LORENZ, "certify", path, after, "--word", name],
                                   text=True, capture_output=True, timeout=30)
            if check.returncode == 0:
                checked += 1
            else:
                assert check.returncode == 1 and ("inconclusive" in check.stderr or
                                                   "invalid Lorenz WebAssembly" in check.stderr)
                assert name in ("ops", "score", "pairScore"), check.stderr
                reason = check.stderr.strip().removeprefix(f"{path}: ")
                print(f"  {name}: engine agreement only ({reason})")
    for name in ("shiftWord", "quotient", "remainder"):
        candidate = root / f"{name}-llvm.wasm"
        report = call("target", FIELDS, "--word", name, "--candidate", candidate, "--control", 0)
        assert "external-1" in report and price(report)["control"] == 0
    masked = root / "shiftWindow-llvm.wasm"
    report = call("target", FIELDS, "--word", "shiftWindow", "--candidate", masked, "--ops", 4)
    assert "external-1" in report and price(report)["ops"] == 4
    call("target", FIELDS, "--word", "shiftWord", "--candidate", masked, error="rejected")
    return count, checked


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--opt", default="opt-21")
    parser.add_argument("--llc", default="llc-21")
    args = parser.parse_args()
    assert NODE and WABT, "requires node and wasm-validate"
    local_assignments()
    recycled_locals()
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        cases = solver(root, args)
        count, checked = differential(root, args)
    print(f"LLVM: {2 + checked}/14 candidates certified, {cases + count} runtime checks")


if __name__ == "__main__":
    main()
