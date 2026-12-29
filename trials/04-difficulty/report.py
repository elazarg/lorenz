"""Tabulate an output directory of run.py or a stored sessions.jsonl. Categories follow the thresholds in README.md."""

from collections import defaultdict
import json
from pathlib import Path
import sys

MODELS = ("claude-opus-5-6", "claude-sonnet-5-6", "claude-haiku-5-5")
SHORT = ("Opus", "Sonnet", "Haiku")
BASIC = ("straight", "loop", "sized", "kernel-price", "exact-run", "every-size", "spending", "replacement",
         "outcomes", "client", "kernel", "provider", "resumable", "repair", "contract")
WRITING = {"client", "kernel", "provider", "resumable", "repair", "composite"}


def label(passed, n):
    share = passed / n
    return "easy" if share >= 5 / 6 else "hard" if share <= 2 / 6 else "mixed"


def table(head, rows):
    out = ["| " + " | ".join(head) + " |", "| " + " | ".join(["---"] + ["---:"] * (len(head) - 1)) + " |"]
    return "\n".join(out + ["| " + " | ".join(map(str, r)) + " |" for r in rows])


def main(folder):
    if folder.endswith(".jsonl"):
        data = [json.loads(line) for line in Path(folder).read_text().splitlines()]
    else:
        data = [json.loads(p.read_text()) for p in sorted(Path(folder).glob("*/*/*/result.json"))]
    group = defaultdict(list)
    for d in data:
        group[d["skill"], d["model"]].append(d)
        if d["skill"] == "composite":
            group[d["task"], d["model"]].append(d)

    def first(key):
        cells = []
        for m in MODELS:
            runs = group[key, m]
            n = sum(d["attempts"][0]["passed"] for d in runs)
            cells.append(f"{n}/{len(runs)} {label(n, len(runs))}" if runs else "–")
        return cells

    def final(key):
        return [f"{sum(d['attempts'][-1]['passed'] for d in group[key, m])}/{len(group[key, m])}" for m in MODELS]

    print("## First attempts by basic skill\n")
    print(table(["Skill", *SHORT], [[f"`{s}`", *first(s)] for s in BASIC]))
    print("\n## Composite tasks, first attempt and after up to two repairs\n")
    names = sorted({d["task"] for d in data if d["skill"] == "composite"})
    print(table(["Task", *SHORT, *(f"{s} repaired" for s in SHORT)],
                [[f"`{t[10:]}`", *(c.split()[0] for c in first(t)), *final(t)] for t in names]))
    print("\n## Basic writing after up to two repairs\n")
    print(table(["Skill", *SHORT], [[f"`{s}`", *final(s)] for s in BASIC if s in WRITING]))
    for kind in ("estimate", "sizes"):
        rungs = sorted({int(d["skill"].split("-")[2]) for d in data if d["skill"].startswith(f"ladder-{kind}")})
        print(f"\n## Ladder: {kind}\n")
        print(table(["Statements", *SHORT], [[n, *(c.split()[0] for c in first(f"ladder-{kind}-{n}"))] for n in rungs]))
    print("\n## Confidence, declined answers and effort\n")
    rows = []
    for m, s in zip(MODELS, SHORT):
        tries = [d["attempts"][0] for d in data if d["model"] == m]
        sure = [t for t in tries if t["confidence"] is not None and t["confidence"] >= 80]
        rows.append([s, len(tries), sum(t["passed"] for t in tries), sum(t["declined"] for t in tries),
                     f"{sum(t['confidence'] or 0 for t in tries) / max(1, len(tries)):.0f}%",
                     f"{sum(not t['passed'] for t in sure)} of {len(sure)}",
                     f"{sum(t['seconds'] for t in tries) / max(1, len(tries)):.0f}",
                     f"{sum(a.get('list_cost') or 0 for d in data if d['model'] == m for a in d['attempts']):.2f}"])
    print(table(["Model", "Sessions", "Passed", "Declined", "Mean confidence", "Wrong when at least 80% sure",
                 "Mean seconds", "List price, USD"], rows))
    print("\n## Which part of a wrong prediction was wrong\n")
    parts = defaultdict(lambda: [0, 0])
    for d in data:
        a = d["attempts"][0]
        if "marks" in a and not a["passed"] and not a["declined"]:
            for k, ok in a["marks"].items():
                kind = d["skill"].rsplit("-", 1)[0] if d["skill"].startswith("ladder") else d["skill"]
                parts[kind, k][0] += not ok
                parts[kind, k][1] += 1
    print(table(["Skill", "Part", "Wrong among failures"], [[s, k, f"{w}/{n}"] for (s, k), (w, n) in sorted(parts.items())]))


if __name__ == "__main__":
    main(sys.argv[1])
