"""Compute the right answers with the checker and score submissions."""

from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
CLI = ROOT / ".lake/build/bin/lorenz"
PROBE = 3000 # sizes compared one by one in the every-size tasks


def lorenz(folder, *args, timeout=60):
    p = subprocess.run([CLI, *map(str, args)], cwd=folder, text=True, capture_output=True, timeout=timeout)
    return p.returncode, p.stdout, p.stderr


def must(folder, *args):
    code, out, err = lorenz(folder, *args)
    if code:
        raise RuntimeError(f"{args}: {err or out}")
    return out


def lay(task, folder):
    """Write the task's files, including the library behind a published interface."""
    for name, body in task["files"].items():
        name, body = body if name == "interface" else (name, body)
        (folder / name).write_text(body)


def rows(out):
    """Read the ranges printed by explore as (low, high, draw or None)."""
    found = []
    for line in out.splitlines():
        if m := re.match(r"cells=(\d+)\.\.(\d+|inf) (?:need|draw=(\d+))", line):
            found.append((int(m[1]), m[2], int(m[3]) if m[3] else None))
    return found


def by_size(ranges):
    table = {}
    for low, high, draw in ranges:
        for n in range(low, min(PROBE, PROBE if high == "inf" else int(high)) + 1):
            table[n] = draw
    return table


def last_drop(out):
    drops = re.search(r"drops=\[(.*?)\](?: spends| published|$)", out.splitlines()[-1])[1]
    found = re.findall(r"\[([\d,]*)\]", drops)
    return found[-1] if found else "none"


def truth(task, folder):
    kind, *more = task["truth"]
    if kind == "portable":
        m = re.match(r"steps<=(\d+) cells<=(\d+) frames<=(\d+)", must(folder, "portable", "client.lor"))
        return dict(zip(task["keys"], m.groups()))
    if kind == "price":
        name, sizes = more
        return {f"n{n}": re.search(r"steps=(\d+)", must(folder, "price", "kernel.lorlib", name, n))[1] for n in sizes}
    if kind == "funding":
        out = must(folder, "funding", "client.lor", more[0])
        return {"draw": re.search(r"draw=(\d+)", out)[1], "cells": re.search(r"cells=(\d+)", out)[1]}
    if kind == "explore":
        return {"ranges": rows(must(folder, "explore", "client.lor", 1))}
    if kind == "spending":
        m = re.search(r"portable spending=\[Calls=(\d+)(?:\.\.(\d+))?\]", must(folder, "portable", "client.lor"))
        return {"low": m[1], "high": m[2] or m[1]}
    if kind == "against":
        code, out, err = lorenz(folder, "check", "new.lorlib", "--against", "old.lorlib")
        why = "none" if code == 0 else "promise" if "ensures" in err else "price" if re.search(
            "price|budget|steps|ceiling", err) else err
        return {"accepted": "yes" if code == 0 else "no", "reason": why}
    if kind == "last":
        last = last_drop(must(folder, "explore", "client.lor", 500))
        must(folder, "portable", "client.lor", "--suffix", last)
        return {"last": last}
    raise ValueError(kind)


def parse(task, text):
    """Read `key: value` lines, or the ranges of an every-size answer."""
    if task["keys"] == ["ranges"]:
        found = re.findall(r"^\s*(\d+)\s+(\d+|inf)\s+(\d+|none)\s*$", text, re.M)
        return {"ranges": [(int(a), b, None if c == "none" else int(c)) for a, b, c in found]}
    pairs = dict(re.findall(r"^\s*(\w+)\s*[:=]\s*(.*?)\s*$", text, re.M))
    return {k: re.sub(r"[\s\[\]]", "", pairs.get(k, "")).lower() for k in task["keys"]}


def grade(task, answer, right):
    """Return which parts are right. The task passes when all of them are."""
    if "ranges" in right:
        want, got = by_size(right["ranges"]), by_size(answer["ranges"])
        gate = {n for n, d in want.items() if d is None}
        return {"admission": gate == {n for n, d in got.items() if d is None} and got.keys() == want.keys(),
                "draws": got == want}
    return {k: answer[k] == right[k] for k in task["keys"]}


def interface(task, folder):
    name, _ = task["files"]["interface"]
    return must(folder, "interface", name, "--resources")


def shown(task):
    """The files an author sees. A library behind an interface shows only its listing."""
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        lay(task, folder)
        view = {}
        for name, body in task["files"].items():
            if name == "interface":
                view[f"interface of {body[0]}"] = interface(task, folder)
            else:
                view[name] = body
        return view


# Writing and contract tasks -------------------------------------------------------------------

POOL = "no budget and no other header claims"
M = 2**32
CASES = [[], [7], [3, 1, 4, 1, 5, 9, 2, 6], [5, 5, 0], [M - 1, 0, 12, 12, 40, 3, 8]]


def model(name, xs):
    """Independent Python versions of the kernels: (extra argument, new words, result)."""
    if name == "runmax":
        return None, [max(xs[:i + 1]) for i in range(len(xs))], None
    if name == "clamp":
        return 5, [min(x, 5) for x in xs], sum(x > 5 for x in xs)
    if name == "flip":
        return None, xs[::-1], None
    if name == "sort":
        return None, sorted(xs), None
    if name == "dedupe":
        kept = [x for i, x in enumerate(xs) if i == 0 or x != xs[i - 1]]
        return None, kept + [0] * (len(xs) - len(kept)), len(kept)
    raise ValueError(name)


def csv(xs):
    return ",".join(map(str, xs)) or "-"


def final_drops(out):
    """The last released array on every row of explore that has one."""
    return {last_drop(line) for line in out.splitlines() if "drops=" in line}


def squash(text):
    return re.sub(r"\s+", " ", re.sub(r"//[^\n]*", "", text)).strip()


def examine(task, folder, test):
    """Run one test on the files in the folder. Return an error message or None."""
    kind, *more = test
    if kind == "portable":
        code, out, err = lorenz(folder, "portable", "client.lor", *more)
        return err or out if code else None
    if kind == "drops":
        code, out, err = lorenz(folder, "explore", "client.lor", 500)
        if code:
            return err or out
        want = "drops=[" + ",".join(f"[{x}]" for x in more) + "]"
        return None if want in out else f"expected {want}, observed {out.splitlines()[-1]}"
    if kind == "outcomes":
        code, out, err = lorenz(folder, "explore", "client.lor", 1)
        if "drops=" not in out:
            return err or out
        return None if final_drops(out) == set(more) else f"expected final arrays {more}, observed {out}"
    if kind == "header":
        code, out, err = lorenz(folder, "check", "client.lor")
        if code:
            return err or out
        text = (folder / "client.lor").read_text()
        if f"delivers ([{more[0]}])" not in squash(text):
            return "the delivery promise was changed or removed"
        return None
    if kind == "behaviour":
        text, want = more
        (folder / "test.lor").write_text(text)
        code, out, err = lorenz(folder, "explore", "test.lor", 4000)
        return None if f"drops={want}" in out else err or f"expected drops={want}, observed {out.splitlines()[-1]}"
    if kind == "tight":
        text = squash((folder / "client.lor").read_text())
        head = re.search(r"\bpool steps (\d+) cells (\d+) frames (\d+) .*?spends ?\(([^)]*)\)", text)
        if not head:
            return "the pool needs a header with steps, cells, frames and spends"
        if {part.split("=")[0].strip() for part in head[4].split(",")} != set(more) or ".." in head[4]:
            return "the header must give an exact amount for every grant"
        code, out, err = lorenz(folder, "portable", "client.lor", "--header")
        estimate = re.match(r"steps<=(\d+) cells<=(\d+) frames<=(\d+)", out)
        if code:
            return err or out
        if not estimate or estimate.groups() != head.groups()[:3]:
            return f"the header is not equal to the estimate {out.splitlines()[0]}"
        return None
    if kind == "bump":
        text = (folder / "client.lor").read_text()
        if "use " in text or len(text.strip().splitlines()) > 40:
            return "the program has an import or more than 40 lines"
        code, out, err = lorenz(folder, "explore", "client.lor", 1)
        if "..inf draw=" not in out:
            return err or out
        draws = [d for *_, d in rows(out) if d is not None]
        peak = draws.index(max(draws))
        return None if draws[0] < draws[peak] > draws[-1] else f"the draw has no peak in the middle:\n{out}"
    if kind == "against":
        name = task["outputs"][0]
        (folder / "reference.lorlib").write_text(next(iter(task["reference"].values())))
        for args in [("check", name), ("check", name, "--against", "reference.lorlib")]:
            code, out, err = lorenz(folder, *args)
            if code:
                return err or out
        return None
    if kind == "kernel":
        head, name = more
        text = (folder / "kernel.lorlib").read_text()
        if squash(head) not in squash(text):
            return "the first line of the function was changed"
        code, out, err = lorenz(folder, "check", "kernel.lorlib")
        if code:
            return err or out
        for xs in CASES:
            extra, words, result = model(name, xs)
            call = f"call {name}(a{'' if extra is None else f', {extra}'}){'' if result is None else ' into r'};"
            body = " ".join(f"push a {x};" for x in xs)
            (folder / "test.lor").write_text(
                f'use "kernel.lorlib";\npool {{ array a; {body} word r = 0; {call} '
                f'array t; push t r; drop r; drop a; drop t; }}\n')
            code, out, err = lorenz(folder, "explore", "test.lor", 4000)
            want = f"drops=[[{','.join(map(str, words))}],[{result or 0}]]"
            if code or want not in out:
                return err or f"on {xs}: expected {want}, observed {out.splitlines()[-1]}"
        return None
    raise ValueError(kind)


def mark_writing(task, answer):
    """Check the submitted files. Return the first error message, or None."""
    for name in task["outputs"]:
        if not answer.get(name, "").strip():
            return f"{name} is missing"
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        lay(task, folder)
        for name in task["outputs"]:
            (folder / name).write_text(answer[name])
        if POOL in task["ask"]:
            if re.search(r"\bpool\s+(steps|cells|frames|draw|spends|delivers|publishes)", answer[task["outputs"][0]]):
                return "the pool has a header"
        for test in task["tests"]:
            try:
                error = examine(task, folder, test)
            except subprocess.TimeoutExpired:
                error = "the checker took too long"
            if error:
                return error.strip()
    return None


def mark_contract(task, answer):
    """Grade the verdict, then the clause by adding it to the published library."""
    right = "yes" if task["clause"] is None else "no"
    marks = {"guaranteed": answer["guaranteed"] == right}
    clause = answer["clause"].strip("` ;")
    if task["clause"] is None:
        marks["clause"] = clause.lower() == "none"
        return marks
    marks["clause"] = False
    if clause.startswith("ensures ") and "\n" not in clause and "{" not in clause:
        with TemporaryDirectory() as tmp:
            folder = Path(tmp)
            lay(task, folder)
            name, body = task["files"]["interface"]
            at = body.index(" {", body.index(task["body"]))
            (folder / name).write_text(body[:at] + f"\n    {clause}" + body[at:])
            if lorenz(folder, "check", name)[0] == 0:
                marks["clause"] = lorenz(folder, "portable", "client.lor", *task["goal"])[0] == 0
    return marks


def message(task):
    """The checker's complaint about the broken file of a repair task."""
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        lay(task, folder)
        code, out, err = lorenz(folder, *task["hidden"]["command"].split())
        if not code:
            raise RuntimeError(f"{task['id']} is not broken")
        return (err or out).strip()
