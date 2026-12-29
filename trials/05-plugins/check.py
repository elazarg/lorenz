"""Check the bench: references pass, damaged ones fail, and inputs include enough of each outcome."""

from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import bench
from briefs import BRIEFS


def attempt(task):
    try:
        lib = task["library"]
        steps, width = re.search(r"budget steps (.+?) width (.+?) \{", lib).groups()
        outcomes = [task["model"](xs, *w) is not None for xs, w in bench.cases(task, "hidden")]
        with TemporaryDirectory() as tmp:
            folder = Path(tmp)
            (folder / "app.lor").write_text(bench.client(task, steps, width))
            (folder / "library.lorlib").write_text(lib)
            error = bench.mark_build(task, folder)
            assert error is None, error
            q = bench.quote(folder, 100)
            (folder / "old.lorlib").write_text(lib)
            assert bench.mark_swap(task, folder) is None, "swap"
            broken = re.sub(r"return (.+?);\n\}\n$", "return 0;\n}\n", lib)
            (folder / "library.lorlib").write_text(broken)
            assert "test failed" in (bench.mark_build(task, folder) or ""), "a broken library passed"
            (folder / "library.lorlib").write_text(lib.replace("budget steps ", "budget steps 90*n*n + "))
            assert "test failed" not in (bench.mark_swap(task, folder) or "test failed"), "a costlier library was accepted"
        return f"{task['name']}: ok, {sum(outcomes)} accepted of {len(outcomes)}, quote at 100 words {q}"
    except Exception as e:
        return f"{task['name']}: FAILED {e!r}"[:900]


if __name__ == "__main__":
    with ThreadPoolExecutor(4) as pool:
        lines = list(pool.map(attempt, BRIEFS.values()))
    print("\n".join(lines))
    raise SystemExit(any("FAILED" in x for x in lines))
