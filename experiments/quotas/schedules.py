"""Stress seven loop bodies against a separate inventory and outbox model."""

from collections import Counter
from dataclasses import dataclass, replace
from pathlib import Path
from random import Random
import re
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
LORENZ = ROOT / ".lake/build/bin/lorenz"
MAX = (1 << 32) - 1
SEED = 251229
KINDS = ["single", "both", "fallback", "wrap", "write", "pop", "hold"]


@dataclass(frozen=True)
class Case:
    kind: str
    visits: int
    a: int
    b: int
    calls: int
    slots: int
    cells: int

    def source(self):
        pay = f"if split c {self.a} as f {{ spend f; }} else {{}}"
        other = f"if split s {self.b} as t {{ spend t; }} else {{}}"
        body = {
            "single": pay,
            "both": pay + other,
            "fallback": f"if split c {self.a} as t {{ spend t; }} else {{ {other} }}",
            "wrap": f"if c.balance + 2 {{ {pay} }} else {{ {other} }}",
            "write": f"reserve log 1 {{ fill log c.balance; {pay} }} else {{}}",
            "pop": f"if pop x = log {{ {other} }} else {{ {pay} }}",
            "hold": f"""if split c {self.a} as f {{
              reserve log 1 {{ fill log s.balance; spend f; }} else {{ merge f into c; }}
            }} else {{}}""",
        }[self.kind]
        return f"""pool with (quota(Calls) c = {self.calls}, quota(Slots) s = {self.slots}) {{
          array log; push log 7;
          repeat {self.visits} {{ {body} }}
          drop log;
        }}"""

    def predict(self):
        calls, slots = self.calls, self.slots
        words, capacity = [7], 1

        def append(value, held):
            nonlocal capacity
            # Two grants, one array header, a temporary share if held.
            # Both backing blocks coexist during a resize.
            if len(words) == capacity:
                if 3 + held + capacity + 2 * capacity > self.cells:
                    return False
                capacity *= 2
            words.append(value)
            return True

        for _ in range(self.visits):
            use_call = use_slot = False
            if self.kind == "single":
                use_call = True
            elif self.kind == "both":
                use_call = use_slot = True
            elif self.kind == "fallback":
                use_call = calls >= self.a
                use_slot = not use_call
            elif self.kind == "wrap":
                use_call = (calls + 2) & MAX != 0
                use_slot = not use_call
            elif self.kind == "write":
                use_call = append(calls, 0)
            elif self.kind == "pop":
                if words:
                    words.pop()
                    use_slot = True
                else:
                    use_call = True
            elif self.kind == "hold":
                use_call = calls >= self.a and append(slots, 1)
            else:
                raise ValueError(self.kind)
            if use_call and calls >= self.a:
                calls -= self.a
            if use_slot and slots >= self.b:
                slots -= self.b
        return {"Calls": calls, "Slots": slots}, words, capacity

    def thresholds(self):
        """At five cells the original log and either fee fit, but no resize does."""
        yield 5
        if self.kind not in ("write", "hold"):
            return
        held = self.kind == "hold"
        writes = min(self.visits, self.calls // self.a) if held else self.visits
        old = 1
        while old < 1 + writes:
            yield 3 + held + 3 * old
            old *= 2


def cases():
    rng = Random(SEED)
    for _ in range(36):
        for kind in KINDS:
            n = rng.choice([1, 4, 16, 32, 64, 128, 200, 256, 400, 512, 800,
                            985, 986, 1024, 1536, 2048, 2560])
            a, b = rng.randrange(1, 6), rng.randrange(1, 6)
            calls = rng.choice([0, 1, rng.randrange(1, 4000), n * a - 1, n * a, MAX])
            slots = rng.choice([rng.randrange(1, 4000), n * b + 1, MAX])
            cells = rng.choice([6, 7, 9, 11, 20, 40, 130, 300, 8192])
            yield Case(kind, n, a, b, calls, slots, cells)


def interval(price, tag):
    match = re.search(rf"{tag}=(\d+)(?:\.\.(\d+))?", price)
    assert match, (tag, price)
    return int(match[1]), int(match[2] or match[1])


def profile(case, path, counts):
    """Check the linked sweep through infinity and compute both extreme payments."""
    text = subprocess.check_output([LORENZ, "explore", path, "5"], text=True, timeout=30)
    header, *rows = text.splitlines()
    assert header.startswith("minimum for cells>=5 "), (case, header)
    starts = list(case.thresholds())
    totals = {"Calls": [], "Slots": []}
    for index, (row, start) in enumerate(zip(rows, starts, strict=True)):
        end = starts[index + 1] - 1 if index + 1 < len(starts) else "inf"
        assert row.startswith(f"cells={start}..{end} "), (case, row[:90])
        left, words, _ = replace(case, cells=start).predict()
        paid = {"Calls": case.calls - left["Calls"], "Slots": case.slots - left["Slots"]}
        csv = ",".join(map(str, words))
        expected = f"drops=[[{csv}]] spends=[Calls={paid['Calls']},Slots={paid['Slots']}]"
        assert row.endswith(expected), (case, row[:90], expected[:90])
        for tag, cost in paid.items():
            totals[tag].append(cost)
    counts["rows"] += len(rows)
    bounds = {tag: (min(values), max(values)) for tag, values in totals.items()}
    if case.kind in ("write", "hold"):
        maximum = case.a * min(case.visits, case.calls // case.a)
        assert bounds == {"Calls": (0, maximum), "Slots": (0, 0)}, case
    else:
        assert all(low == high for low, high in bounds.values()), case
    return bounds


def check(case, path, control, counts):
    remaining, words, capacity = case.predict()
    bounds = profile(case, path, counts)
    price = subprocess.check_output([LORENZ, "portable", path], text=True, timeout=10)
    trace = subprocess.check_output(
        [LORENZ, "trace", path, "1000000", str(case.cells), "0"], text=True, timeout=10)
    drops = [line for line in trace.splitlines() if line.startswith("drop ")]
    csv = ",".join(map(str, words))
    assert drops == [f"drop length={len(words)} capacity={capacity} words=[{csv}]"], case
    for tag, grant in [("Calls", case.calls), ("Slots", case.slots)]:
        paid = grant - remaining[tag]
        amounts = re.findall(rf"^quota {tag} spend (\d+)$", trace, re.M)
        assert sum(map(int, amounts)) == paid, (case, tag, paid)
        assert f"quota {tag} return {remaining[tag]}" in trace.splitlines(), (case, tag)
        lo, hi = interval(price, tag)
        old_lo, old_hi = interval(control, tag)
        low, high = bounds[tag]
        assert old_lo <= lo <= low <= paid <= high <= hi <= old_hi <= grant, (
            case, tag, control, price, paid, bounds)
        counts["before"] += old_lo == old_hi
        counts["exact" if lo == hi else "wide"] += 1
        counts["variable"] += low != high
        counts["tight"] += (lo, hi) == (low, high)
    counts["programs"] += 1


if __name__ == "__main__":
    results = {kind: Counter() for kind in KINDS}
    with TemporaryDirectory() as folder:
        examples = list(cases())
        paths = [Path(folder) / f"loop{i}.lor" for i in range(len(examples))]
        for case, path in zip(examples, paths):
            path.write_text(case.source())
        probe = subprocess.run(
            ["lake", "env", "lean", "--run", HERE / "Bounds.lean", *paths],
            cwd=ROOT, timeout=120, text=True, capture_output=True)
        if probe.returncode:
            raise RuntimeError(probe.stdout + probe.stderr)
        controls = probe.stdout.splitlines()
        for case, path, control in zip(examples, paths, controls, strict=True):
            check(case, path, control, results[case.kind])
    for kind, counts in results.items():
        print(f"{kind:9} {counts['before']:2} -> {counts['exact']:2} exact, {counts['wide']:2} wider, "
              f"{counts['variable']:2} variable, {counts['tight']:2} tight")
    total = sum(results.values(), Counter())
    print(f"Seed {SEED}, {total['programs']} matching programs, "
          f"{total['before']} -> {total['exact']} exact intervals and {total['wide']} wider intervals.")
    print(f"{total['rows']} matching storage intervals, {total['variable']} variable charges, "
          f"{total['tight']} tight ranges, {total['wide'] - total['variable']} missed constants.")
