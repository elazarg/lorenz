"""Exercise Lorenz's compiler, its independent checker, and an external engine.

Run from the repository root. --all covers every shipped pool, including
each funded interval boundary and its neighboring source budgets.
"""
from itertools import product
from pathlib import Path
import random
import json
import re
import shutil
import subprocess
import sys
import tempfile

LORENZ = Path(".lake/build/bin/lorenz")
NODE = shutil.which("node")
WABT = shutil.which("wasm-validate")
MAX = (1 << 32) - 1
SAMPLE = Path("examples/ingest.lor")
COSTS = ("ops", "bytes", "stack", "control", "locals", "pages")


def call(*args, error=None):
    p = subprocess.run([LORENZ, *map(str, args)], capture_output=True, text=True, timeout=30)
    if error is None:
        assert p.returncode == 0 and not p.stderr, (args, p.stderr[:500])
        return p.stdout.strip()
    assert p.returncode == 1 and error in p.stderr, (args, p.returncode, p.stderr[:500])
    return p.stderr


def price(text):
    return {k: int(re.search(rf"\b{k}=(\d+)", text).group(1)) for k in COSTS}


def compile_pool(src, dst, *flags):
    bill = price(call("compile", src, dst, *flags))
    assert bill["bytes"] == dst.stat().st_size and bill["pages"] >= 1
    limits = [item for key in COSTS for item in ("--" + key, bill[key])]
    assert price(call("certify", src, dst, *limits)) == bill
    if WABT:
        subprocess.run([WABT, dst], check=True, timeout=15)
    return bill


def engine(module, samples):
    js = """
    import {readFileSync} from 'node:fs';
    import {load, format} from './tools/run.mjs';
    const run = load(readFileSync(process.argv[1]));
    const samples = JSON.parse(readFileSync(0, 'utf8'));
    console.log(JSON.stringify(samples.map(args => format(run(...args)))));
    """
    out = subprocess.run([NODE, "--input-type=module", "-e", js, module],
                         text=True, input=json.dumps(samples), capture_output=True, timeout=30)
    assert out.returncode == 0, (module, out.stderr[:500])
    return json.loads(out.stdout)


def boundaries(src):
    points = {(0, 0, 0), (MAX, MAX, MAX)}
    for line in call("explore", src, 0).splitlines()[1:]:
        interval = re.match(r"cells=(\d+)\.\.(\d+|inf) (.*)", line)
        assert interval, (src, line)
        lo, hi, info = interval.groups()
        endpoints = {int(lo), MAX if hi == "inf" else min(MAX, int(hi))}
        for n in endpoints:
            if n > MAX:
                continue
            if info.startswith("need "):
                points.add((MAX, n, MAX))
                continue
            draw, frames = (int(re.search(fr"{name}=(\d+)", info).group(1))
                            for name in ("draw", "frames"))
            points.add((min(draw, MAX), n, min(frames, MAX)))
            if 0 < draw <= MAX and frames <= MAX:
                points.add((draw - 1, n, frames))
            if 0 < frames <= MAX and draw <= MAX:
                points.add((draw, n, frames - 1))
    return sorted(points)


def reference(src, args):
    p = subprocess.run([LORENZ, "trace", src, *map(str, args)], capture_output=True,
                       text=True, timeout=30)
    if p.returncode:
        assert p.returncode == 1 and "inconclusive" not in p.stderr
        assert ("only" in p.stderr or "available steps" in p.stderr), (src, args, p.stderr)
        return "denied"
    return p.stdout.strip()


def check_run(src, module, points=None):
    if not NODE:
        return 0
    samples = points or boundaries(src)
    actual = engine(module, samples)
    assert len(samples) == len(actual)
    for b, got in zip(samples, actual):
        expected = reference(src, b)
        assert got == expected, (src, b, got[:500], expected[:500])
    return len(samples)


def changes(root):
    # Zero versus positive needs no explicit comparison to one.
    single = root / "one.lor"
    single.write_text("pool { word x = 3; drop x; }")
    unit = root / "one.wasm"
    assert compile_pool(single, unit)["ops"] <= 8
    small_trials = check_run(single, unit)
    chosen = root / "ingest.wasm"
    best = compile_pool(SAMPLE, chosen)
    trace = [(d, n, f) for d in (46, 49, 50, 55, 56) for n in (7, 8, 9, 10, 11) for f in (1, 2)]
    trials = small_trials + check_run(SAMPLE, chosen, trace)
    for k, value in best.items():
        call("certify", SAMPLE, chosen, "--"+k, value - 1, error="no validated candidate fits")
    modes = [("--baseline",), ("--min", "bytes"), ("--control", 0), ("--stack", 2)]
    bills = []
    for i, opts in enumerate(modes):
        alt = root / f"alt{i}.wasm"
        bills.append(compile_pool(SAMPLE, alt, *opts))
        trials += check_run(SAMPLE, alt, trace)
    base, small, flat, shallow = bills
    assert best["ops"] < base["ops"] and small["bytes"] < best["bytes"]
    assert flat["control"] == 0 and flat["ops"] > best["ops"]
    assert shallow["stack"] <= 2 and shallow["ops"] == best["ops"]
    original = chosen.read_bytes()
    # Explicit submissions must pass even if a built-in choice wins.
    flags = ["--candidate", root / "alt0.wasm"]
    assert price(call("target", SAMPLE, *flags)) == best
    assert "external-2" in call("target", SAMPLE, *flags, "--candidate", chosen)
    call("certify", SAMPLE, chosen, *flags, error="only applies when generating")
    call("target", SAMPLE, "--candidate", error="missing path")
    call("target", SAMPLE, *flags * 9, error="at most eight")
    call("target", SAMPLE, "--baseline", *flags, error="choose --baseline")
    call("target", SAMPLE, *flags, "--candidate", unit, error="external-2 rejected")
    call("compile", SAMPLE, chosen, "--baseline", error="exists")
    assert chosen.read_bytes() == original
    call("certify", SAMPLE, chosen, "--min", "bytes", error="generating code")
    call("target", SAMPLE, "--ops", 8, "--ops", 9, error="duplicate")
    call("target", SAMPLE, "--rows", 23, error="unknown target option")
    call("target", SAMPLE, "--cost", error="incomplete")
    call("target", SAMPLE, "--min", "seconds", error="unknown cost")
    call("target", SAMPLE, "--stack", "-2", error="nonnegative")
    empty = root / "absent.wasm"
    call("compile", SAMPLE, empty, "--ops", 0, error="no validated candidate fits")
    bad = root / "bad.lor"
    bad.write_text(SAMPLE.read_text().replace("pool steps 56", "pool steps 50"))
    call("compile", bad, empty, error="at 9 cells")
    assert not empty.exists()
    source = Path("examples/stock/receipts.lor")
    call("compile", source, empty, "--allow", "Boards=2,Chips=4,Calls=2", error="requests 3")
    assert not empty.exists()
    compile_pool(source, empty, "--allow", "Boards=3,Chips=5,Calls=4")
    call("certify", source, empty, "--allow", "-", error="quota")
    bad.write_text(SAMPLE.read_text().replace("push decode 99", "push decode 98")
                   .replace("([99]", "([98]"))
    call("certify", bad, chosen, error="wrong admission, usage or events")
    tampered = root / "tampered.wasm"
    # Keep the module well formed in the last case. The changed word is
    # only used by the final interval, after the admission hole.
    for changed in (original[1:], original[:-1], original+b"\0",
                    original[:-1]+bytes([original[-1] ^ 1])):
        tampered.write_bytes(changed)
        call("certify", SAMPLE, tampered, error="")
    if WABT:
        subprocess.run([WABT, tampered], check=True)
    if NODE:
        for values in (["7"], ["-1", "7", "2"], ["56", str(MAX + 1), "2"]):
            got = subprocess.run([NODE, "tools/run.mjs", chosen, *values], capture_output=True)
            assert got.returncode == 2
    return trials


def compile_word(src, dst, name, *opts):
    report = call("compile", src, dst, "--word", name, *opts)
    bill = price(report)
    assert bill["bytes"] == dst.stat().st_size and bill["pages"] == 0
    limits = [item for key in COSTS for item in ("--" + key, bill[key])]
    upper = int(re.search(r"result<=(\d+)", report).group(1))
    check = call("certify", src, dst, "--word", name, "--result", upper, *limits)
    assert price(check) == bill and f"result<={upper} " in check
    if WABT:
        subprocess.run([WABT, dst], check=True, timeout=15)
    return bill


def words(root):
    fields = Path("examples/compiler/fields.lorlib")
    digits = Path("examples/words.lor")
    raw = root / "raw.lorlib"
    raw.write_text(fields.read_text().replace("ensures result <= 15", "")
                   .replace("ensures result <= 16", ""))
    assert "proof result<=15 prior=4294967295" in call("price", fields, "lane", 0)
    assert "lorenz_steps<=12 " in call("target", raw, "--word", "lane", "--result", 15)
    call("target", raw, "--word", "lane", "--result", 15, "--baseline", error="result<=19")
    call("target", raw, "--word", "lane", "--result", 14, error="insufficient")
    call("target", raw, "--result", 14, error="requires --word")
    call("target", raw, "--word", "lane", "--allow", "-", error="requires a pool")
    call("target", raw, "--word", "absent", error="unknown word helper")
    call("target", raw, "--word", "lane", "--word", "lane", error="duplicate")
    bad = root / "bad.lorlib"
    bad.write_text(fields.read_text().replace("result <= 15", "result <= 14"))
    call("check", bad, error="15 exceeds 14")
    bad.write_text(fields.read_text().replace("ensures result <= 15", ""))
    call("check", bad, error="'laneNumber' result bound")
    score = lambda x: min(15, sum(map(int, str(x))))
    cases = [
        (fields, "lane", 1, lambda x: x & 15),
        (fields, "laneNumber", 1, lambda x: (x & 15) + 1),
        (fields, "shiftWindow", 2, lambda x, y: x >> (y & 31)),
        (fields, "shiftWord", 2, lambda x, y: (x >> y) if y < 32 else 0),
        (fields, "quotient", 2, lambda x, y: x // y if y else 0),
        (fields, "remainder", 2, lambda x, y: x % y if y else x),
        (fields, "offset", 1, lambda x: (x + 7) & MAX),
        (digits, "score", 1, score),
        (digits, "pairScore", 2, lambda x, y: score(x) + score(y)),
    ]
    rng = random.Random(0x57564D)
    edges = [0, 1, 7, 10, 11, 15, 16, 31, 32, 33, 63, 64, 99, 1 << 31, MAX-1, MAX]
    count = 0
    results = {}
    for src, name, n, oracle in cases:
        samples = list(product(edges, repeat=n))
        samples.extend(tuple(rng.getrandbits(32) for _ in range(n)) for _ in range(256))
        for mode, opts in (("best", []), ("baseline", ["--baseline"]), ("small", ["--min", "bytes"])):
            dst = root / f"{name}-{mode}.wasm"
            results[name, mode] = compile_word(src, dst, name, *opts)
            if NODE:
                actual = engine(dst, samples)
                assert len(actual) == len(samples)
                for args, got in zip(samples, actual):
                    assert got == str(oracle(*args)), (name, mode, args, got, oracle(*args))
                count += len(samples)
    assert results["shiftWindow", "best"]["control"] == 0
    assert results["shiftWord", "best"]["control"] == 1
    assert results["offset", "best"]["ops"] == 4
    assert results["pairScore", "best"]["ops"] < results["pairScore", "baseline"]["ops"]
    assert results["pairScore", "small"]["bytes"] < results["pairScore", "best"]["bytes"]
    # An inclusive comparison would shift by 32 on the raw machine.
    data = (root / "shiftWord-best.wasm").read_bytes()
    assert data.count(b"\x41\x20\x49") == 1
    changed = root / "inclusive.wasm"
    changed.write_bytes(data.replace(b"\x41\x20\x49", b"\x41\x20\x4d"))
    if WABT:
        subprocess.run([WABT, changed], check=True)
    if NODE:
        assert engine(changed, [(71, 32)]) == ["71"]
    call("certify", fields, changed, "--word", "shiftWord", error="inconclusive")
    call("target", fields, "--word", "shiftWord", "--candidate", changed, error="external-1 rejected")
    return count


def pool_examples():
    """Closed clients use the three-budget ABI. Open entries have their own driver."""
    for path in sorted(Path("examples").rglob("*.lor")):
        if not call("check", path).startswith("plugin "):
            yield path


def main():
    extended = "--all" in sys.argv
    if extended or "--require-engine" in sys.argv:
        assert NODE and WABT, "the full experiment needs Node and wasm-validate"
    paths = list(pool_examples()) if extended else [
        Path("examples") / name for name in
        ["booking.lor", "ingest.lor", "ingest-structural.lor", "median.lor", "words.lor",
         "quotas/retry.lor", "quotas/pair.lor", "stock/receipts.lor"]]
    with tempfile.TemporaryDirectory() as name:
        work = Path(name)
        count = changes(work)
        word_count = words(work)
        for i, src in enumerate(paths):
            dst = work / f"client{i}.wasm"
            compile_pool(src, dst)
            count += check_run(src, dst)
    print(f"WebAssembly: {len(paths)} pools, {count} pool and {word_count} word comparisons, "
          f"node={'yes' if NODE else 'skipped'}, wabt={'yes' if WABT else 'skipped'}")


if __name__ == "__main__":
    main()
