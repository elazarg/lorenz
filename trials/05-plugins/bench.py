"""Build, certify and test plugins with the checker of this checkout."""

import json
from pathlib import Path
import random
import re
import subprocess
from tempfile import TemporaryDirectory

from briefs import BRIEFS

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
CLI = ROOT / ".lake/build/bin/lorenz"
CASES = 400


def call(folder, *args, timeout=60):
    p = subprocess.run([str(a) for a in args], cwd=folder, text=True, capture_output=True, timeout=timeout)
    return p.returncode, p.stdout.strip(), p.stderr.strip()


def lorenz(folder, *args):
    return call(folder, CLI, *args)


def client(task, steps, width):
    return (f'use "library.lorlib";\nplugin app upto {task["limit"]} budget steps {steps} width {width}\n'
            "  publish with quota(Calls);\n")


def quote(folder, n):
    """Steps and cells the plugin asks for at input length n."""
    code, out, err = lorenz(folder, "price", "app.lor", n)
    found = re.search(r"steps<=(\d+) cells<=(\d+)", out, re.S)
    if code or not found:
        raise ValueError(err or out)
    return int(found[1]), int(found[2])


def build(folder, swap=()):
    """Return an error message, or None after writing app.wasm."""
    (folder / "app.wasm").unlink(missing_ok=True)
    extra = ("--replace", *swap) if swap else ()
    for args in (("check", "app.lor", *extra), ("compile", "app.lor", "app.wasm", *extra),
                 ("certify", "app.lor", "app.wasm", *extra)):
        try:
            code, out, err = lorenz(folder, *args)
        except subprocess.TimeoutExpired:
            return f"lorenz {' '.join(args)}: no answer in 60 seconds"
        if code:
            return f"$ lorenz {' '.join(args)}\n{err or out}"
    return None


def execute(folder, runs):
    p = subprocess.run(["node", HERE / "batch.mjs", ROOT / "tools/plugin.mjs"], text=True, capture_output=True,
                       input=json.dumps({"wasm": str(folder / "app.wasm"), "runs": runs}), timeout=60)
    if p.returncode:
        raise ValueError(p.stderr[-800:])
    return json.loads(p.stdout)


def cases(task, seed):
    rng = random.Random(f"{task['name']}/{seed}")
    return [([], [5, 1][:task["words"]]), *(task["make"](rng) for _ in range(CASES))]


def behave(task, folder, seed):
    """Compare the binary with the model at the exact quote, one step and one cell below, and with no credit."""
    quotes, runs, want = {}, [], []
    for xs, words in cases(task, seed):
        if len(xs) not in quotes:
            quotes[len(xs)] = quote(folder, len(xs))
        steps, cells = quotes[len(xs)]
        right = task["model"](xs, *words)
        runs.append([xs, [steps, cells, 1, 1, *words]])
        want.append([1, None] if right is None else [4, right])
        for low in ([steps - 1, cells, 1, 1], [steps, cells - 1, 1, 1]):
            if min(low) >= 0:
                runs.append([xs, [*low, *words]])
                want.append([0, None])
        runs.append([xs, [steps, cells, 1, 0, *words]])
        want.append([1, None] if right is None else [2, None])
    for (xs, args), w, got in zip(runs, want, execute(folder, runs)):
        if w != got:
            show = lambda r: {0: "denied", 1: "rejected", 2: "valid, no credit", 4: f"published {r[1]}"}.get(r[0], str(r))
            words = f" with word arguments {args[4:]}" if args[4:] else ""
            return f"input {xs}{words}, steps {args[0]}, cells {args[1]}, credits {args[3]}\nexpected: {show(w)}\nobserved: {show(got)}"
    return None


def test(task, folder):
    """The first failing visible case, else the first failing case of a second set nobody is shown."""
    try:
        error = behave(task, folder, "shown")
        if error:
            return "test failed: " + error
        return "hidden" if behave(task, folder, "hidden") else None
    except (ValueError, subprocess.TimeoutExpired) as e:
        return f"the plugin could not be run: {e}"


def header(task, text):
    """The client must fix a budget and the limit of the brief."""
    flat = re.sub(r"\s+", " ", re.sub(r"//[^\n]*", "", text))
    m = re.search(r"plugin app upto (\d+) budget steps (.+?) width (.+?) publish with quota ?\(Calls\);", flat)
    if not m:
        return "app.lor needs `plugin app upto LIMIT budget steps P width W publish with quota(Calls);`"
    return None if int(m[1]) == task["limit"] else f"app.lor must accept up to {task['limit']} words"


def mark_build(task, folder):
    error = header(task, (folder / "app.lor").read_text()) or build(folder) or test(task, folder)
    return error


def mark_swap(task, folder):
    """`old.lorlib` is the first library, `library.lorlib` the new one. The client imports library.lorlib."""
    new, old = folder / "library.lorlib", folder / "old.lorlib"
    text = new.read_text()
    (folder / "new.lorlib").write_text(text)
    new.write_text(old.read_text())
    try:
        for args in (("check", "new.lorlib", "--against", "library.lorlib"),
                     ("relink", "app.lor", "library.lorlib", "new.lorlib")):
            code, out, err = lorenz(folder, *args)
            if code:
                return f"$ lorenz {' '.join(args)}\n{err or out}"
        error = build(folder, ("library.lorlib", "new.lorlib"))
        return error or test(task, folder)
    finally:
        new.write_text(text)


def interface(folder):
    code, out, err = lorenz(folder, "interface", "library.lorlib")
    if code:
        raise ValueError(err)
    return out
