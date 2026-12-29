"""Replay the first plugin study with tighter output widths.

Run python3 experiments/review/widths.py [--lorenz PATH] [--baseline PATH].
The optional baseline runs first, with the same inputs and checks.
Every provider is the final passing reply. Swaps inherit the build's client.
Only width expressions change. All generated files live in a temporary directory.
"""
from argparse import ArgumentParser
from collections import Counter
import json
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
TRIAL = ROOT / "trials/05-plugins"
sys.dont_write_bytecode = True
sys.path.insert(0, str(TRIAL))
import bench
from run import sections

RATES = {"redact": 1, "unpack": 4}


def solutions():
    rows = [json.loads(line) for line in (TRIAL / "runs/first/sessions.jsonl").read_text().splitlines()]
    clients = {}
    for kind in ("build", "swap"):
        seen = set()
        for row in rows:
            name = row["brief"]
            if row["kind"] != kind or name not in RATES:
                continue
            key = (name, row["model"], row["run"])
            answer = row["attempts"][-1]
            assert key not in seen and row["passed"] and answer["passed"], key
            seen.add(key)
            files = sections(answer["reply"])
            if kind == "build":
                clients[key] = files
            original = clients[key]
            label = f"{kind}/{row['model'].split('-')[1]}/{row['run']}"
            yield name, label, original, files["library.lorlib"], answer["quote_at_100"]
        assert len(seen) == 12 and seen == clients.keys()
    for name in RATES:
        task = bench.BRIEFS[name]
        src = task["library"]
        steps, width = re.search(r"budget steps (.+?) width (.+?) \{", src).groups()
        original = {"app.lor": bench.client(task, steps, width), "library.lorlib": src}
        yield name, "reference", original, src, None


def tighten(text, rate):
    match, = re.finditer(r"\bwidth\s+([n0-9*+ ]+?)(?=\s*(?:\{|publish\b))", text)
    return text[:match.start(1)] + ("n" if rate == 1 else f"{rate}*n") + text[match.end(1):]


def invoke(folder, *args):
    code, out, err = bench.lorenz(folder, *args)
    if code:
        raise AssertionError((args, code, err or out))
    return out


def boundaries(name, limit):
    if name == "redact":
        return [[], [48], [49, 50, 51], [49, 50, 51, 52], [49, 50, 51, 0],
                [49, 50, 51, 52, 256], [2**32 - 1], [49] * limit]
    return [[], [8], [8, 17], [1, 2**32 - 1], [0, 17], [9, 1],
            [8, 17, 8], [8, 17] * (limit // 2)]


def trace(folder, xs, grant, expected):
    text = invoke(folder, "trace", "app.lor", ",".join(map(str, xs)) or "-", *grant)
    status, sent, spent, left = re.search(
        r"status=(\d+) sent=(none|\[[^\]]*\]) spent=(\d+) remaining=(\d+)", text).groups()
    payload = None if sent == "none" else json.loads(sent)
    assert [int(status), payload] == expected, (xs, grant, text)
    assert int(spent) == int(payload is not None) and int(left) + int(spent) == grant[3]
    use = re.search(r"work=(\d+) cells=(\d+) frames=(\d+)", text)
    work, peak, frames = map(int, use.groups())
    assert work <= grant[0] and peak <= grant[1] and frames <= grant[2]
    if payload is not None:
        assert len(xs) + len(payload) <= peak
    if int(status) == 0:
        assert (work, peak, frames) == (0, 0, 0)


def exercise(folder, name):
    """Execute the original seeded sets in Node. Check boundary cases in both engines."""
    task = bench.BRIEFS[name]
    runs, expected, quotes = [], [], {}

    def add(xs, source):
        n = len(xs)
        if n not in quotes:
            quotes[n] = bench.quote(folder, n)
        steps, cells = quotes[n]
        assert cells == (1 + RATES[name]) * n
        result = task["model"](xs)
        if n == task["limit"]:
            assert len(result) + n == cells
        valid = result is not None
        for paid, room, calls, want in (
                (steps, cells, 1, [4, result] if valid else [1, None]),
                (steps - 1, cells, 1, [0, None]),
                (steps, cells - 1, 1, [0, None]),
                (steps, cells, 0, [2 if valid else 1, None])):
            if min(paid, room) < 0:
                continue
            grant = [paid, room, 1, calls]
            if source:
                trace(folder, xs, grant, want)
            runs.append([xs, grant])
            expected.append(want)

    for seed in ("shown", "hidden"):
        for xs, words in bench.cases(task, seed):
            assert not words
            add(xs, False)
    generated = len(runs)
    for xs in boundaries(name, task["limit"]):
        add(xs, True)
    observed = bench.execute(folder, runs)
    for args, got, want in zip(runs, observed, expected, strict=True):
        if got != want:
            raise AssertionError((name, args, got, want))
    return generated, len(runs) - generated


def check(folder, name, original, src, recorded):
    rate = RATES[name]
    client = folder / "app.lor"
    library = folder / "library.lorlib"
    client.write_text(original["app.lor"])
    library.write_text(src)
    old = bench.quote(folder, 100)
    if recorded is not None:
        assert list(old) == recorded
    (folder / "narrow.lorlib").write_text(tighten(src, rate))
    code, price, err = bench.lorenz(folder, "price", "narrow.lorlib", "app", 100)
    if code == 1 and "cannot prove 'app' width estimate" in err:
        return None
    if code:
        raise AssertionError((code, err or price))
    assert re.search(rf"^stream app n=100 pass_steps=\d+ width={rate * 100}$", price, re.M), price
    proof = re.search(r"^\s*(width proof[^\n]+)", price, re.M)
    assert proof, price

    # First relink the narrower provider with no changes to the frozen client.
    library.write_text(original["library.lorlib"])
    invoke(folder, "check", "narrow.lorlib", "--against", "library.lorlib")
    link = invoke(folder, "relink", "app.lor", "library.lorlib", "narrow.lorlib")
    assert "identical admission gates" in link, link
    library.write_text((folder / "narrow.lorlib").read_text())
    assert bench.quote(folder, 100) == old
    before = invoke(folder, "target", "app.lor")

    # Only the client can lower the host's gate.
    client.write_text(tighten(original["app.lor"], rate))
    invoke(folder, "check", "app.lor")
    new = bench.quote(folder, 100)
    assert new == (old[0], (1 + rate) * 100) and new[1] < old[1]
    target = invoke(folder, "target", "app.lor")
    assert invoke(folder, "compile", "app.lor", "app.wasm") == target
    assert invoke(folder, "certify", "app.lor", "app.wasm") == target
    pages = [int(re.search(r"\bpages=(\d+)", text)[1]) for text in (before, target)]
    assert pages[1] <= pages[0]
    generated, extra = exercise(folder, name)
    delta = f"cells(100)={old[1]}->{new[1]} pages={pages[0]}->{pages[1]}"
    return f"{delta} {proof[1]}", generated, extra


def replay(cli):
    bench.CLI = cli.resolve()
    passed, total = Counter(), Counter()
    generated = boundaries_run = 0
    for name, label, original, src, recorded in solutions():
        group = "references" if label == "reference" else name
        total[group] += 1
        with TemporaryDirectory() as tmp:
            result = check(Path(tmp), name, original, src, recorded)
        print(f"{name}/{label} " + ("width unproved" if result is None else result[0]), flush=True)
        if result is not None:
            passed[group] += 1
            generated += result[1]
            boundaries_run += result[2]
    for group in [*RATES, "references"]:
        print(f"{group} {passed[group]}/{total[group]} passed, {total[group] - passed[group]} unproved")
    authors = sum(passed[name] for name in RATES)
    print(f"authors {authors}/24 passed, {24 - authors} unproved")
    print(f"source traces {boundaries_run}, Wasm invocations {generated + boundaries_run} "
          f"({generated} seeded, {boundaries_run} boundary)")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--lorenz", type=Path, default=bench.CLI)
    parser.add_argument("--baseline", type=Path)
    args = parser.parse_args()
    if args.baseline:
        print("Baseline")
        replay(args.baseline)
    print("Current")
    replay(args.lorenz)
