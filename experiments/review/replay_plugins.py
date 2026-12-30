"""Replay the successful 05-plugins submissions offline with this checkout's CLI and Node host.

The archive contains the clients and quotes at 100 words. Reconstruct the other
grants from those clients and regenerate the shown and hidden sets with the
original generators. No author sessions are started and no trial files written.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from functools import cache
import json
from math import prod
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]


def original(client, n):
    """The frozen clients use only sums and products of n and constants."""
    text = " ".join(re.sub(r"//[^\n]*", "", client).split())
    match = re.search(r"budget steps (.+?) width (.+?) publish ", text)
    if not match:
        raise ValueError("missing explicit client price")

    def price(poly):
        return sum(prod(n if x.strip() == "n" else int(x) for x in term.split("*"))
                   for term in poly.split("+"))

    return price(match[1]) + 4, n + price(match[2])


def archive(path, trial, briefs):
    records = {}
    for line in path.read_text().splitlines():
        row = json.loads(line)
        key = row["kind"], row["model"], row["brief"], row["run"]
        final = row["attempts"][-1]
        if key in records or not (row["passed"] and final["passed"]):
            raise ValueError(f"unexpected session {key}")
        records[key] = trial.sections(final["reply"]), tuple(final["quote_at_100"])
    models = {key[1] for key in records}
    expected = {(kind, m, b, i) for m in models for b in briefs for i in (1, 2)
                for kind in ("build", "swap")}
    expected.update(("own", m, "own", i) for m in models for i in (1, 2, 3))
    if len(models) != 3 or len(briefs) != 7 or records.keys() != expected:
        raise ValueError("expected 42 build/swap pairs and 9 own designs")
    return records


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT, help="checkout with the frozen trial and Node host")
    parser.add_argument("--lorenz", type=Path, help="override the built compiler")
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    trial = args.root.resolve() / "trials/05-plugins"
    sys.dont_write_bytecode = True
    sys.path.insert(0, str(trial))
    import bench
    import run  # only the original reply parser and own-example scorer

    if args.lorenz:
        bench.CLI = args.lorenz.resolve()
    records = archive(trial / "runs/first/sessions.jsonl", run, bench.BRIEFS)
    quote, execute = bench.quote, bench.execute
    batches = {}

    # Reuse the frozen scorers unchanged. Never let a new price silently
    # make an old test pass. Shown and hidden often share input lengths.
    @cache
    def anchored(folder, n):
        want = original((folder / "app.lor").read_text(), n)
        got = quote(folder, n)
        if got != want:
            raise ValueError(f"price at {n} words changed from {want} to {got}")
        return want

    def counted(folder, requests):
        results = execute(folder, requests)
        if len(results) != len(requests):
            raise ValueError("incomplete Node response")
        batches[folder].append(len(results))
        return results

    bench.quote, bench.execute = anchored, counted

    def replay(key):
        kind, model, brief, number = key
        files, at100 = records[key]
        with TemporaryDirectory() as tmp:
            folder = Path(tmp)
            batches[folder] = []
            if kind == "swap":
                built, _ = records["build", model, brief, number]
                (folder / "old.lorlib").write_text(built["library.lorlib"])
                (folder / "app.lor").write_text(built["app.lor"])
            else:
                (folder / "app.lor").write_text(files["app.lor"])
            (folder / "library.lorlib").write_text(files["library.lorlib"])
            if kind == "own":
                (folder / "examples.txt").write_text(files["examples.txt"])
                error = run.mark_free(folder)
            elif kind == "build":
                error = bench.mark_build(bench.BRIEFS[brief], folder)
            else:
                error = bench.mark_swap(bench.BRIEFS[brief], folder)
            if error:
                raise ValueError(error)
            if anchored(folder, 100) != at100:
                raise ValueError(f"price differs from archived quote {at100}")
            if len(batches[folder]) != (1 if kind == "own" else 2):
                raise ValueError("incomplete test sets")
            return batches.pop(folder)

    passed, requests = Counter(), Counter()
    with ThreadPoolExecutor(args.jobs) as workers:
        jobs = {key: workers.submit(replay, key) for key in records}
        for key, job in jobs.items():
            try:
                counts = job.result()
            except Exception as error:
                print(*key, "FAILED", error, file=sys.stderr, flush=True)
                continue
            passed[key[0]] += 1
            for seed, n in zip(("examples",) if key[0] == "own" else ("shown", "hidden"), counts):
                requests[seed] += n
    print(f"Passed {passed['build']}/42 builds, {passed['swap']}/42 swaps, {passed['own']}/9 own designs")
    print(f"Node requests: {requests['shown']} shown, {requests['hidden']} hidden, "
          f"{requests['examples']} author examples")
    return int(sum(passed.values()) != len(records))


if __name__ == "__main__":
    raise SystemExit(main())
