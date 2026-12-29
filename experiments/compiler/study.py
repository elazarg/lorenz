"""Replay the compiler study from the repository root. See REPORT.md."""

import argparse
import csv
from itertools import product
import json
from pathlib import Path
import random
import shutil
import subprocess
import sys
import tempfile

from machine import Machine, MASK

sys.path.insert(0, str(Path("tests").resolve()))
import wasm  # reuse the CLI driver, boundary sampler and Lorenz reference

FIELDS = Path("examples/compiler/fields.lorlib")
DYNAMIC = ("ops", "stack", "control")
MODES = {"baseline": ("--baseline",), "default": ()}


def engine(path, cases):
    """Both the raw i32 and the observation through the shipped host ABI."""
    js = """
    import {readFileSync} from 'node:fs';
    import {load, format} from './tools/run.mjs';
    const bytes = readFileSync(process.argv[1]);
    const {run} = new WebAssembly.Instance(new WebAssembly.Module(bytes)).exports;
    const host = load(bytes);
    const cases = JSON.parse(readFileSync(0, 'utf8'));
    console.log(JSON.stringify(cases.map(a => [run(...a) >>> 0, format(host(...a))])));
    """
    raw = subprocess.check_output([wasm.NODE, "--input-type=module", "-e", js, path],
                                  input=json.dumps(cases), text=True, timeout=30)
    return json.loads(raw)


def measure(kind, name, mode, path, bill, cases, expected):
    vm = Machine(path)
    observed = {key: 0 for key in DYNAMIC}
    for key, value in vm.fixed.items():
        assert bill[key] == value, (name, mode, key, bill[key], value)
    for args, want, (raw, actual) in zip(cases, expected, engine(path, cases), strict=True):
        word, count = vm.run(args)
        assert raw == word, (name, mode, args, raw, word)
        assert actual == want, (name, mode, args, actual[:256], want[:256])
        for k in DYNAMIC:
            observed[k] = max(observed[k], getattr(count, k))
    row = dict(kind=kind, name=name, mode=mode, samples=len(cases),
               denied=expected.count("denied"), **bill)
    for k in DYNAMIC:
        upper = getattr(vm.structural, k)
        assert observed[k] <= bill[k] <= upper, (row, k, observed[k], upper)
        row["max_" + k] = observed[k]
        row["structural_" + k] = upper
    return row


def pools(root, old):
    for src in sorted(Path("examples").rglob("*.lor")):
        points = set(wasm.boundaries(src))
        modes = MODES.copy()
        if src == wasm.SAMPLE:
            points.update(product((46, 49, 50, 55, 56), (7, 8, 9, 10, 11), (1, 2)))
            modes.update(flat=("--control", 0), shallow=("--ops", 18, "--stack", 2))
        samples = sorted(points)
        expected = [wasm.reference(src, args) for args in samples]
        current = wasm.call("check", src)
        if old:
            previous = subprocess.check_output([old, "check", src], text=True, timeout=30)
            assert previous.strip() == current, src
        if src == wasm.SAMPLE:
            readings = dict(zip(samples, expected))
            assert [readings[50, c, 2] == "denied" for c in (7, 9, 11)] == [False, True, False]
            retry, immediate = [readings[56, c, 2] for c in (9, 11)]
            assert "short by 2" in retry and "refused" not in immediate
            assert "words=[11,23,31]" in retry and "words=[11,23,31]" in immediate
        for mode, opts in modes.items():
            dst = root / f"{mode}.wasm"
            bill = wasm.compile_pool(src, dst, *opts)
            yield measure("pool", str(src), mode, dst, bill, samples, expected)
            dst.unlink()


def helpers(root):
    def score(n):
        return min(15, sum(map(int, str(n))))

    digits = Path("examples/words.lor")
    yield FIELDS, "lane", 1, lambda x: x & 15
    yield FIELDS, "laneNumber", 1, lambda x: (x & 15) + 1
    yield FIELDS, "shiftWindow", 2, lambda x, n: x >> (n & 31)
    yield FIELDS, "shiftWord", 2, lambda x, n: x >> n if n < 32 else 0
    yield FIELDS, "quotient", 2, lambda x, n: x // n if n else 0
    yield FIELDS, "remainder", 2, lambda x, n: x % n if n else x
    yield FIELDS, "offset", 1, lambda x: (x + 7) & MASK
    yield digits, "score", 1, score
    yield digits, "pairScore", 2, lambda x, y: score(x) + score(y)
    # Independent fixtures for nonzero, equality, wraparound and a large
    # left shift. Test the lowered words after crossing the ABI.
    tests = {
        "mulAdd": ("x * y + 17", lambda x, y: (x * y + 17) & MASK),
        "equal": ("select(x == y, ~x, -y)", lambda x, y: (~x if x == y else -y) & MASK),
        "compare": ("(x <= y) + (x > y) + (x != y)", lambda x, y: 1 + (x != y)),
        "choose": ("select(y, x, !x)", lambda x, y: x if y else int(x == 0)),
        "shiftLeft": ("x << y", lambda x, y: (x << y) & MASK if y < 32 else 0),
        "distance": ("max(x, y) - min(x, y)", lambda x, y: abs(x - y)),
        "toggle": ("(x ^ y) & (x | y)", lambda x, y: x ^ y),
    }
    src = root / "operators.lorlib"
    src.write_text("".join(f"fn {name}(word x, word y) returns word steps infer "
                           f"{{ return {expr}; }}\n" for name, (expr, _) in tests.items()))
    for name, (_, oracle) in tests.items():
        yield src, name, 2, oracle


def words(root):
    rng = random.Random(20261229)
    edges = (0, 1, 7, 10, 15, 16, 31, 32, 33, 63, 64, 255, 1 << 30, 1 << 31, MASK - 1, MASK)
    for src, name, arity, oracle in helpers(root):
        samples = list(product(edges, repeat=arity))
        samples.extend(tuple(rng.getrandbits(32) for _ in range(arity)) for _ in range(256))
        if name in ("score", "pairScore"):
            # A long run of zero digits can leave the final sum below 15.
            samples.append((10**9,) * arity)
        expected = [str(oracle(*args)) for args in samples]
        modes = MODES.copy()
        if name == "pairScore":
            modes.update(small=("--min", "bytes"))
        for mode, opts in modes.items():
            dst = root / f"{name}-{mode}.wasm"
            bill = wasm.compile_word(src, dst, name, *opts)
            yield measure("word", name, mode, dst, bill, samples, expected)


def rebind(root):
    # Same client and successful header. The first two reservations change
    # order, so an old binary is no longer evidence for the new provider.
    batch = root / "batch"
    shutil.copytree("examples/batch", batch)
    original = batch / "records-first.lorlib"
    replacement = batch / "offsets-first.lorlib"
    src = batch / "publish.lor"
    wasm.call("relink", src, original, replacement)
    a = root / "records.wasm"
    b = root / "offsets.wasm"
    cases = [(30, n, 2) for n in range(2, 11)]
    before = [wasm.reference(src, args) for args in cases]
    bill = wasm.compile_pool(src, a)
    yield measure("provider", "publish", "records", a, bill, cases, before)
    shutil.copyfile(replacement, original)
    wasm.call("check", src)
    rejection = wasm.call("certify", src, a, error="")
    assert "return value varies" in rejection or "wrong admission, usage or events" in rejection
    after = [wasm.reference(src, args) for args in cases]
    assert before[5].startswith("reserve 3") and after[5].startswith("reserve 2")
    assert before[5].splitlines()[2:] == after[5].splitlines()[2:]
    bill = wasm.compile_pool(src, b)
    yield measure("provider", "publish", "offsets", b, bill, cases, after)


# Cells must be zero to enter the outer else, so the nested then cannot run.
# The deliberately unreachable arm attempts unsigned division by zero.
DEAD = r"""
(module
  (func (export "run") (param i32 i32 i32) (result i32)
    local.get 1
    if (result i32)
      local.get 0 i32.const 3 i32.ge_u i32.const 4 i32.mul
    else
      local.get 1
      if (result i32)
        i32.const 1 i32.const 2 i32.const 3 i32.const 0
        i32.div_u i32.add i32.add
      else
        i32.const 0
      end
    end
    return)
  (memory (export "memory") 1 1)
  (data (i32.const 0) "VR\01\00\03\06\01\00\00\00\00"))
"""


def conditional(root):
    src = root / "single.lor"
    src.write_text("pool { word x = 3; drop x; }")
    cases = list(product((0, 2, 3, MASK), (0, 1, MASK), (0, MASK)))
    expected = [wasm.reference(src, args) for args in cases]
    dst = root / "gate.wasm"
    bill = wasm.compile_pool(src, dst, "--ops", 8)
    yield measure("gate", "single", "default", dst, bill, cases, expected)

    def assemble(name, text):
        wat = root / (name + ".wat")
        out = root / (name + ".wasm")
        wat.write_text(text)
        subprocess.run(["wat2wasm", wat, "-o", out], check=True, timeout=10)
        return out

    dead = assemble("dead", DEAD)
    bill = wasm.price(wasm.call("certify", src, dead, "--ops", 8, "--stack", 2))
    row = measure("gate", "single", "hand", dead, bill, cases, expected)
    assert (row["structural_ops"], row["structural_stack"]) == (12, 4)
    assert (row["max_ops"], row["max_stack"]) == (8, 2)
    yield row
    # Keep the binary well typed. Each change breaks one independent fact.
    live = assemble("live", DEAD.replace("      local.get 1", "      local.get 1 i32.eqz"))
    wasm.call("certify", src, live, error="cannot rule out a trap")
    charge = assemble("net", DEAD.replace(r"\03\06", r"\03\04"))
    wasm.call("certify", src, charge, error="wrong admission, usage or events")
    # The CLI prints only the cell peak. A hidden negative net charge must
    # still fail even though the display alone would miss it.
    hidden = assemble("refund", DEAD.replace(r"\01\00\00\00\00", r"\01\01\00\00\00"))
    wasm.call("certify", src, hidden, error="wrong admission, usage or events")
    wrong_type = assemble("type", DEAD.replace("i32 i32 i32)", "i32 i32 i64)"))
    wasm.call("certify", src, wrong_type, error="invalid Lorenz WebAssembly")


def reorder(root):
    # Hold all gates, amounts and final budgets fixed. Only the order of
    # the two split/spend pairs changes.
    impl = root / "fees.lorlib"
    alt = root / "alternate.lorlib"
    src = root / "client.lor"
    src.write_text("""use "fees.lorlib";
pool steps 11 cells 2 frames 1 spends (Tokens = 3) with (quota(Tokens) q = 5) {
  call collect(q);
}""")
    for path, amounts in ((impl, (1, 2)), (alt, (2, 1))):
        body = "".join(f"if split q {k} as fee {{ spend fee; }} else {{}}\n" for k in amounts)
        path.write_text("proc collect(quota(Tokens) q) {\n" + body + "}\n")
    wasm.call("relink", src, impl, alt)
    cases = list(product((10, 11), (1, 2, 3), (0, 1)))
    prior = wasm.call("explore", src, 0)
    for mode in ("one", "two"):
        path = root / f"{mode}.wasm"
        bill = wasm.compile_pool(src, path)
        traces = [wasm.reference(src, args) for args in cases]
        yield measure("provider", "fees", mode, path, bill, cases, traces)
        if mode == "one":
            shutil.copyfile(alt, impl)
            assert prior == wasm.call("explore", src, 0)
            wasm.call("certify", src, path, error="wrong admission, usage or events")


def stress(root):
    # 34 storage intervals force the fallback beyond the small tree search.
    src = root / "thresholds.lor"
    jobs = [f"array a; reserve a {n} {{ fill a 1; }} else {{}} drop a;" for n in range(1, 33)]
    src.write_text("pool {\n" + "\n".join(jobs) + "\n}")
    cases = wasm.boundaries(src)
    expected = [wasm.reference(src, b) for b in cases]
    for mode, opts in MODES.items():
        path = root / f"stress-{mode}.wasm"
        bill = wasm.compile_pool(src, path, *opts)
        yield measure("stress", "thresholds", mode, path, bill, cases, expected)

    # Reuse the nested call pattern from tests/project_review.py. The Lorenz
    # pool has no declared budget. An exhausted checker must still stop.
    chain = [f"proc f{i+1}(array a) {{ call f{i}(a); call f{i}(a); }}" for i in range(16)]
    src.write_text("proc f0(array a) { push a 1; }\n" + "\n".join(chain) +
                   "\npool { array a; call f16(a); drop a; }")
    path = root / "exhausted.wasm"
    wasm.call("compile", src, path, error="inconclusive: checker work limit reached")
    assert not path.exists()


def controls(root, old):
    if old:
        prior = subprocess.run([old, "check", FIELDS], text=True, capture_output=True, timeout=30)
        assert prior.returncode == 1 and "4294967295 exceeds 15" in prior.stderr
    assert "WebAssembly proof result<=15" in wasm.call("price", FIELDS, "lane", 0)
    negative = root / "false.lorlib"
    negative.write_text(FIELDS.read_text().replace("result <= 15", "result <= 14"))
    wasm.call("check", negative, error="15 exceeds 14")
    best = wasm.price(wasm.call("target", wasm.SAMPLE))
    shallow = wasm.price(wasm.call("target", wasm.SAMPLE, "--ops", best["ops"], "--stack", 2))
    wasm.call("target", wasm.SAMPLE, "--ops", best["ops"], "--stack", 2,
              "--control", shallow["control"] - 1,
              error="no validated candidate fits")
    wasm.call("target", wasm.SAMPLE, "--ops", best["ops"] - 1, error="no validated candidate fits")
    wasm.call("target", "examples/stock/receipts.lor", "--allow", "-", error="quota")


def compare(label, pairs):
    for k in wasm.COSTS:
        print(label, k, sum(r[k] for r, _ in pairs), sum(s[k] for _, s in pairs),
              sum(s[k] < r[k] for r, s in pairs), sum(s[k] == r[k] for r, s in pairs),
              sum(s[k] > r[k] for r, s in pairs))


def summarize(rows, earlier):
    print("kind modules samples denied")
    for kind in sorted({r["kind"] for r in rows}):
        subset = [r for r in rows if r["kind"] == kind]
        print(kind, len(subset), sum(r["samples"] for r in subset), sum(r["denied"] for r in subset))
    print("kind metric baseline_sum default_sum smaller equal larger")
    for kind in ("pool", "word", "stress"):
        cases = {(r["name"], r["mode"]): r for r in rows if r["kind"] == kind}
        compare(kind, [(base, cases[name, "default"]) for (name, mode), base in cases.items()
                       if mode == "baseline"])
    if earlier:
        pairs = []
        for row in rows:
            if row["kind"] == "pool" and row["mode"] == "default":
                report = subprocess.check_output([earlier, "target", row["name"]],
                                                 text=True, timeout=30)
                pairs.append((wasm.price(report), row))
        compare("earlier-optimizer", pairs)
    print("metric observed_below_certified certified_below_structural")
    for k in DYNAMIC:
        print(k, sum(r["max_" + k] < r[k] for r in rows),
              sum(r[k] < r["structural_" + k] for r in rows))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    output = parser.add_mutually_exclusive_group()
    output.add_argument("--csv", action="store_true", help="write each measured row instead of sums")
    output.add_argument("--earlier", type=Path, help="also compare an earlier optimizer's pool bills")
    parser.add_argument("--previous", type=Path, help="also compare the precompiler checker")
    args = parser.parse_args()
    if not __debug__:
        parser.error("the experiment requires Python assertions")
    for cmd in ("node", "wasm-validate", "wat2wasm", "wasm2wat"):
        if not shutil.which(cmd):
            parser.error(f"missing {cmd}")
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp)
        controls(root, args.previous)
        rows = [*conditional(root), *rebind(root), *reorder(root), *stress(root),
                *words(root), *pools(root, args.previous)]
    if args.csv:
        writer = csv.DictWriter(sys.stdout, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)
    else:
        summarize(rows, args.earlier)


if __name__ == "__main__":
    main()
