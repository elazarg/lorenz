"""Fixed fees before and after a storage request. Check both extreme executions."""

from collections import Counter
from pathlib import Path
from random import Random
import subprocess
from tempfile import TemporaryDirectory

from schedules import Case, MAX, LORENZ, interval


def grid():
    rng = Random(1331)
    for _ in range(300):
        visits = rng.choice([0, 1, 2, 3, 4, 7, 11, 16, 17, 30, 31, 32, 33, 55, 99,
                             123, 160, 199, 200, 220, 230, 263, 280, 300, 324, 340,
                             365, 369, 371, 380, 400, 416, 444, 445, 446, 447, 488,
                             511, 512, 900, 1011, 1400, 1500, 2000, 2300, 2560])
        fee = rng.choice([1, 2, 3, 4, 5, 7, 13, 32, 145, 65537, MAX])
        n = visits * fee
        grant = rng.choice([0, 1, fee - 1, fee, fee + 1, n - 1, n, n + 1,
                            rng.randint(0, 3 * (visits + 1) * fee), MAX, MAX - 1])
        grant = max(0, min(MAX, grant))
        for order in ("hold", "write"):
            case = Case(order, visits, fee, 1, grant, 5, 5)
            yield order, visits, fee, grant, 5, case.source()


def empty_log():
    rng = Random(42123)
    for _ in range(240):
        visits = rng.randint(1, 2475)
        fee = rng.randint(1, 511)
        grant = rng.randrange(2 * (visits + 1) * fee)
        for order in ("hold", "write"):
            if order == "hold":
                body = f"""if split c {fee} as t {{
                  reserve out 1 {{ fill out c.balance; spend t; }} else {{ merge t into c; }}
                }} else {{}}"""
                minimum = 3
            else:
                body = f"""reserve out 1 {{
                  fill out c.balance;
                  if split c {fee} as t {{ spend t; }} else {{}}
                }} else {{}}"""
                minimum = 2
            source = f"""pool with (quota(Calls) c = {grant}) {{
              array out;
              repeat {visits} {{ {body} }}
              drop out;
            }}"""
            yield order, visits, fee, grant, minimum, source


def check(path, data):
    counts = Counter()
    for order, visits, fee, grant, minimum, source in data:
        path.write_text(source)
        maximum = fee * min(visits, grant // fee)
        for cells, cost in [(minimum, 0), (8192, maximum)]:
            result = subprocess.check_output([LORENZ, "funding", path, str(cells)], text=True, timeout=10)
            expected = f"quota Calls peak={grant} net={cost} returned={grant - cost}"
            assert expected in result.splitlines(), (source, result, expected)
        price = subprocess.check_output([LORENZ, "portable", path], text=True, timeout=10)
        lo, hi = interval(price, "Calls")
        assert lo == 0 and maximum <= hi <= grant, (source, price, maximum)
        if "quota(Slots)" in source:
            assert interval(price, "Slots") == (0, 0)
        counts["tight" if maximum == hi else "loose"] += 1
        counts[order] += 1
    return counts


def consecutive(path):
    """Check both sides of the change in the work assigned to one visit."""
    total = 0
    for order in ("hold", "write"):
        for grant in (5, 5001):
            for visits in range(225, 531):
                case = Case(order, visits, 7, 1, grant, 5, 6)
                path.write_text(case.source())
                result = subprocess.check_output([LORENZ, "portable", path], text=True, timeout=10)
                want = 7 * min(visits, grant // 7)
                assert interval(result, "Calls") == (0, want), (case, result, want)
                assert interval(result, "Slots") == (0, 0), (case, result)
                total += 1
    return total


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        file = Path(folder) / "fees.lor"
        for label, data in [("Grid", grid()), ("Empty log", empty_log())]:
            counts = check(file, data)
            print(label, dict(counts), flush=True)
            assert counts["loose"] == 0
        print(f"Consecutive visits, {consecutive(file)} tight ranges.")

