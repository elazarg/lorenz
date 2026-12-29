"""Probe late changes of branch with a known initial balance and two possible fees."""

from collections import Counter
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

LORENZ = Path(__file__).resolve().parents[2] / ".lake/build/bin/lorenz"
MAX = (1 << 32) - 1


def thresholds(n, c):
    """Just before, on and after depletion, the last visit, and powers of two."""
    points = {0, 1, 4, 13, c - 1, c - 2, c // 2, c, c + 1, c - n, c - n + 1,
              c - n - 1, c - n + 2}
    points.update(c - max(n // 2 + x, 1) for x in range(-2, 3))
    points.update(c - (1 << i) for i in range(12))
    return sorted(k for k in points if 0 <= k <= MAX)


def cases():
    for c in range(5, 1205, 10):
        yield "original", 2048, c, "c.balance", c, 5
        yield "original", 2048, c, "c.balance + 2", c, 0
        yield "original", 2048, c, "c.balance - 4", c - 4, 5
    for n, c in [(2048, 1100), (2048, 2048), (2048, 2350), (2400, 3200), (2048, MAX)]:
        for k in thresholds(n, c):
            # Subtraction modulo 2^32 gives zero precisely at equality.
            # When k exceeds the grant the first arm runs even at zero.
            used = min(n, c - k if c >= k else c)
            rest = min(n - used, 5) if c >= k else 0
            yield "threshold", n, c, f"c.balance - {k}", used, rest
            yield "threshold", n, c, f"c.balance != {k}", used, rest
            yield "equivalent", n, c, f"c.balance + {(-k) & MAX}", used, rest
            paid = min(n, max(c - k, 0))
            yield "threshold", n, c, f"c.balance > {k}", paid, min(n - paid, 5)
            yield "equivalent", n, c, f"!({k} >= c.balance)", paid, min(n - paid, 5)


def check(path, n, c, guard, calls, slots):
    path.write_text(f"""pool with (quota(Calls) c = {c}, quota(Slots) s = 5) {{
      repeat {n} {{
        if {guard} {{ if split c 1 as t {{ spend t; }} else {{}} }}
        else {{ if split s 1 as u {{ spend u; }} else {{}} }}
      }}
    }}""")
    expected = f"Calls={calls},Slots={slots}"
    for command in [("portable", path), ("verify", path, 30000, 3, 0)]:
        result = subprocess.run([LORENZ, *map(str, command), "--spends", expected],
                                text=True, capture_output=True, timeout=10)
        if result.returncode:
            raise AssertionError((n, c, guard, expected, command[0], result.stderr))


if __name__ == "__main__":
    results = Counter()
    with TemporaryDirectory() as folder:
        path = Path(folder) / "guard.lor"
        for group, *params in cases():
            check(path, *params)
            results[group] += 1
    print(f"Guard checks with exact portable and linked payments: {dict(results)}")

