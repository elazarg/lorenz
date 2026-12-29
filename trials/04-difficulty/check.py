"""Check the bench before use: every task has an answer, and wrong answers fail."""

from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory

import bench
from battery import TASKS


def perturb(right):
    if "ranges" in right:
        return {"ranges": [(a, b, None if d is None else d + 1) for a, b, d in right["ranges"]]}
    key = next(iter(right))
    return {**right, key: right[key] + "0"}


def check(task):
    if task["kind"] == "predict":
        with TemporaryDirectory() as tmp:
            bench.lay(task, Path(tmp))
            right = bench.truth(task, Path(tmp))
        assert all(bench.grade(task, right, right).values()), task["id"]
        assert not all(bench.grade(task, perturb(right), right).values()), task["id"]
        assert not all(bench.grade(task, bench.parse(task, ""), right).values()), task["id"]
    elif task["kind"] == "contract":
        yes = task["clause"] is None
        good = {"guaranteed": "yes" if yes else "no", "clause": task["clause"] or "none"}
        assert all(bench.mark_contract(task, good).values()), task["id"]
        bad = {"guaranteed": "no" if yes else "yes", "clause": "none"}
        assert not all(bench.mark_contract(task, bad).values()), task["id"]
        assert not bench.mark_contract(task, {**good, "clause": "ensures q.balance <= 9"})["clause"], task["id"]
    else:
        assert bench.mark_writing(task, task["reference"]) is None, (task["id"], bench.mark_writing(task, task["reference"]))
        assert bench.mark_writing(task, {}) is not None
        unchanged = {n: task["files"].get(n, "pool {}\n") for n in task["outputs"]}
        assert bench.mark_writing(task, unchanged) is not None, task["id"]
    return bench.shown(task)


def attempt(task):
    try:
        check(task)
    except Exception as e:
        return f"{task['id']}: {e!r}"


if __name__ == "__main__":
    with ThreadPoolExecutor(4) as pool:
        problems = [p for p in pool.map(attempt, TASKS) if p]
    if problems:
        raise SystemExit("\n".join(problems))
    print(len(TASKS), "tasks in", len({t["skill"] for t in TASKS}), "skills. Answers accepted and wrong answers rejected.")
