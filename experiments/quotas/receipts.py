"""Price a client from two public listings. Vary stock, tariffs, room and contract strength."""

from collections import Counter
from dataclasses import dataclass
from itertools import product
from pathlib import Path
from random import Random
import re
import subprocess
from tempfile import TemporaryDirectory

from schedules import ROOT, LORENZ, MAX, interval

STOCK = ROOT / "examples/stock"
WORKER = ROOT / "examples/quotas/worker.lorlib"


def run(*args):
    return subprocess.check_output([LORENZ, *map(str, args)], text=True, timeout=20)


@dataclass(frozen=True)
class Bill:
    steps: int
    cells: int
    frames: int
    growth: int


def listings(stock, worker):
    """Read just the public names, storage facts and fixed-rate price lines."""
    procedures = {}
    for file, names, arrays in [(stock, "Boards,Chips", "no"), (worker, "Calls", "yes")]:
        text = run("interface", file, "--resources")
        assert f"resources fixed=2 arrays={arrays} quotas=[{names}]" in text
        for name, *rates in re.findall(
                r"^proc (\w+).*\n  steps<=s\+\((\d+)\) cells<=2\*s\+(\d+) frames<=(\d+) n=s\+(\d+)$",
                text, re.M):
            procedures[name] = Bill(*map(int, rates))
    assert len(procedures) == 6, procedures
    return procedures


def price(bills, n, p):
    setup = [bills[name] for name in ("inventory", "start", "stop", "count")]
    assert all(b.cells == b.growth == 0 for b in setup)
    # Three grants and returns, an array and a drop, four dispatches.
    work = 8 + sum(b.steps for b in setup)
    # Preparing one empty position costs two ticks, a push and a trim.
    work += 10*p
    visit = [bills["assemble"], bills["send"]]
    work += n * (2 + sum(b.steps for b in visit))  # one tick and one argument
    peak = sum(b.cells for b in visit)
    carry = 3 * sum(b.growth for b in visit)
    extra = min(n * peak, (n-1) * carry + max(peak, carry)) if n else 0
    return work, 4 + 3*p + extra, max(b.frames for b in bills.values())


def tariffs(source, boards, chips):
    """Use the same fee in the public laws and the two requests."""
    for name, old, new in [("boards", 1, boards), ("chips", 2, chips)]:
        for op in [">=", "<=", "-", ""]:
            cut = int(op == "<=")
            key = f"{name} {op} " if op else f"split {name} "
            assert key + str(old-cut) in source
            source = source.replace(key + str(old-cut), key + str(new-cut))
    return source


def worker_contract(level):
    text = WORKER.read_text()
    if level != "both":
        text = text.replace("    ensures job.left.room >= job.room - 1\n", "")
        text = text.replace("    ensures job.right.room == job.room\n", "")
    if level == "neither":
        text = text.replace("    ensures job.room == out.spare\n", "")
    return text


def client(source, n, p, boards, chips):
    return (source.replace("repeat 4 {\n", f"repeat {n} {{\n")
            .replace("repeat 2 { ", f"repeat {p} {{ ")
            .replace("boards = 3", f"boards = {boards}")
            .replace("chips = 5", f"chips = {chips}")
            .replace("calls = 4", f"calls = {n}"))


def cases():
    for level in ("neither", "initial", "both"):
        for p in range(5):
            yield 4, p, 3, 5, level
    for n in [0, 1, 2, 4, 32, 64, 100, 128, 200, 256, 400, 512, 640, 1000, 1234]:
        for p in sorted({0, 1, 2, n//2, max(0, n-2), max(0, n-1), n}):
            for boards, chips in [(10000, 10000), (3, 5)]:
                yield n, p, boards, chips, "both"
    rng = Random(709)
    for _ in range(100):
        n = rng.randrange(1, 1250)
        p = rng.choice([0, 1, n, n-1, rng.randrange(n)])
        yield n, p, rng.choice([0, MAX, rng.randrange(n*4)]), rng.randrange(n*8), "both"


def boundaries():
    """Change how close the first uncertain send is to the last visit."""
    counts = (set(range(180, 221, 2)) | set(range(498, 571)) |
              set(range(579, 1200, 23)) | set(range(20, 490, 17)))
    for n in sorted(counts):
        for p in (n//2, n-1, n-2, n-3, n-8, 0):
            yield n, p, 10000, 10000, "both"


def study(folder, inputs, linked):
    original = (STOCK / "receipts.lor").read_text().replace("../quotas/worker.lorlib", "worker.lorlib")
    template = original[:original.index("pool ")] + "pool " + original[original.index("with ("):]
    stock, worker, path = (folder / s for s in ("stock.lorlib", "worker.lorlib", "client.lor"))
    counts, missed = Counter(), []
    for source, (a, b) in product(("stock.lorlib", "chips-first.lorlib"), ((1, 2), (3, 7))):
        stock.write_text(tariffs((STOCK / source).read_text(), a, b))
        worker.write_text(WORKER.read_text())
        bills = listings(stock, worker)
        last = None
        for n, p, boards, chips, level in inputs:
            if level != last:
                worker.write_text(worker_contract(level))
                assert listings(stock, worker) == bills
                last = level
            path.write_text(client(template, n, p, boards, chips))
            k = min(n, boards // a, chips // b)
            lo = {"neither": 0, "initial": min(p, k, 1), "both": min(p, k)}[level]
            steps, cells, frames = price(bills, n, p)
            estimate = run("portable", path)
            assert estimate.startswith(f"steps<={steps} cells<={cells} frames<={frames}\n"), (
                estimate, steps, cells, frames, n, p)
            got = [interval(estimate, name) for name in ("Boards", "Chips", "Calls")]
            want = [(a*k, a*k), (b*k, b*k), (lo, k)]
            if got != want:
                missed.append((source, a, b, n, p, boards, chips, level, want, got))
            counts["fixed" if lo == k else "range"] += 1
            if linked:
                paid = f"Boards={a*k},Chips={b*k},Calls={k}"
                words = ",".join(["17"] * k) or "-"
                run("verify", path, steps, cells, frames, "--spends", paid, "--drops", words)
                counts["linked"] += 1
                check = subprocess.run([LORENZ, "portable", path, "--suffix", words],
                                       text=True, capture_output=True, timeout=20)
                assert check.returncode == 0 or (check.returncode == 1 and not check.stdout and
                                                 "cannot prove suffix=" in check.stderr), check
                category = "optional" if lo < k else ("short" if k <= 64 else "long")
                counts[category] += 1
                if (check.returncode == 0) != (category != "optional"):
                    missed.append(("suffix", source, a, b, n, p, boards, chips, level, lo, k,
                                   check.stdout[:120], check.stderr[-120:]))
    return counts, missed


if __name__ == "__main__":
    grid = list(dict.fromkeys(cases()))
    extra = sorted(set(boundaries()) - set(grid))
    with TemporaryDirectory() as directory:
        for name, inputs, linked in [("Receipts", grid, True), ("Visit boundaries", extra, False)]:
            counts, missed = study(Path(directory), inputs, linked)
            print(name, dict(counts), "missed predictions", len(missed), flush=True)
            assert not missed, missed[:5]
