"""Compare the typed driver with small, independent models of the client paths."""
import itertools
import json
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
MAX = 2**32 - 1
rows = {}


def oracle(fn, xs, args, cells):
    """Tag, data, capacity, call draw/peak/frames, debit, refusals and exclusive cell cut."""
    n = len(xs)
    free = cells - n - 1
    if free < 0:
        return "denied staging"
    if fn == "encodeFrom":
        data = [(x - y) & MAX for x, y in zip(xs, args + xs)]
        draw = 4 + 9*n
        return "array", data, n, (draw, 0, 2), draw, 0, "-"
    if fn == "frame":
        if free < 2:
            return "denied call"
        data = [y for x in xs for y in ([0, 0] if x == 0 else [x])] + [0, 1]
        m, z = len(data), xs.count(0)
        if m > 8:  # Neither planning pass asks for storage.
            draw = 26 + 16*n + 4*z
            return "right", xs, n, (draw, 2, 2), draw, 0, "-"
        draw = 31 + 17*n + 5*z
        if free < 1 + m:
            return "right", xs, n, (draw, 2, 2), draw - m + 1, 2, n + 2 + m
        if free == 1 + m:  # Releasing the saved count pays for the retry.
            draw += 11 + 8*n + 2*z
            return "left", data, m, (draw, 1 + m, 2), draw, 1, cells + 1
        return "left", data, m, (draw, 2 + m, 2), draw, 0, "-"
    cap = max(1, 2*n)
    if free < cap:
        tag, draw, work, frames = {
            "preallocate": ("array", n + 4, 3, 1),
            "insort_right": ("right", n + 4, 3, 1),
            "appendPair": ("right", n + 7, 7, 2),
        }[fn]
        return tag, xs, n, (draw, 0, frames), work, 1, n + 1 + cap
    if fn == "preallocate":
        return "array", xs, cap, (n + 4, cap, 1), n + 3, 0, "-"
    if fn == "appendPair":
        if n < 2:  # First block is full after exactly one push.
            if cells < 1 + 3*cap:
                return "right", xs + args[:1], cap, (14 + 2*n, cap, 2), 13 + n, 1, 1 + 3*cap
            draw = 16 + 2*n
            return "left", xs + args, 2*cap, (draw, 3*cap - n, 2), draw, 0, "-"
        return "left", xs + args, cap, (15+n, cap, 2), 15+n, 0, "-"
    assert fn == "insort_right"
    data, carry, draw = [], args[0], 15 + 6*n
    for x in xs + [MAX]:
        draw += 6 * (x > carry)
        data.append(min(x, carry))
        carry = max(x, carry)
    if xs == sorted(xs):
        assert data == sorted(xs + args)
    return "left", data, cap, (draw, cap, 2), draw, 0, "-"


def sweep(fn, xs, args=()):
    xs, args = list(xs), list(args)
    n = len(xs)
    csv = ",".join(map(str, xs)) or "-"
    seen = set()
    for cells in range(n, 3*n + 10):
        result = oracle(fn, xs, args, cells)

        def add(steps, frames, expected):
            key = " ".join(map(str, [fn, csv, steps, cells, frames] + args))
            rows[key] = expected

        if isinstance(result, str):
            add(1000, 10, result)
            continue
        tag, data, cap, call, work, refused, cut = result
        draw, peak, frames = call
        total = (draw + n + 3, peak + n + 1, frames)
        want = (tag, data, cap, (n + 3, n + 1, 0), call, total, work + n + 3, cap + 1, refused, str(cut))
        add(total[0], frames, want)
        if cut not in seen:
            seen.add(cut)
            add(total[0] - 1, frames, "denied call")
            add(total[0], frames - 1, "denied call")
            add(n + 2, frames, "denied staging")


for n in range(4):
    for xs in itertools.product((0, 1, MAX), repeat=n):
        for w in (0, 1, MAX):
            sweep("insort_right", xs, [w])
        sweep("encodeFrom", xs, [MAX])
for n in range(5):
    for xs in itertools.product((0, 1), repeat=n):
        sweep("frame", xs)
    sweep("appendPair", range(n), [MAX, 0])
    sweep("preallocate", range(n))
for xs in ([42, 0, 7], [1]*6, [1]*7):
    sweep("frame", xs)
for c in range(6, 14):
    # More storage can deny an otherwise paid request for one intermediate cell count.
    key = f"frame 42,0,7 93 {c} 2"
    if c == 11:
        rows[key] = "denied call"
    else:
        assert key in rows
for request in ("move - 10 1 1", "encodeFrom - 100 4 3", "frame - 100 4 3 8",
                "appendPair 1 60 4 2 8 4294967296", "frame -1 100 8 4"):
    rows[request] = "invalid"

# No allocation is needed after staging. A generous source grant still cannot
# turn exhaustion of the separate checker allowance into a definitive denial.
rows["sortWords 4,3,2,1,0 345 6 2"] = (
    "array", list(range(5)), 5, (8, 6, 0), (337, 0, 2), (345, 6, 2), 345, 6, 0, "-")
big = ",".join(map(str, reversed(range(256))))
rows[f"sortWords {big} 100000000 257 2"] = "inconclusive:"
csv = ",".join(["0"] * 4096)
rows[f"encodeFrom {csv} 40967 4097 2 0"] = (
    "array", [0] * 4096, 4096, (4099, 4097, 0), (36868, 0, 2), (40967, 4097, 2), 40967, 4097, 0, "-")
rows[f"encodeFrom {csv},0 50000 5000 2 0"] = "invalid"

process = subprocess.run(
    ["lake", "env", "lean", "--run", HERE / "Run.lean", HERE / "cases.lorlib"],
    cwd=HERE.parents[2], env=dict(os.environ, LEAN_NUM_THREADS="1"),
    input="\n".join(rows) + "\n", text=True, stdout=subprocess.PIPE, check=True,
)
for (key, want), row in zip(rows.items(), process.stdout.splitlines(), strict=True):
    if isinstance(want, str):
        assert row.startswith(want + " "), (key, want, row)
        continue
    tag, *parts = row.split()
    fields = dict(part.split("=") for part in parts)

    def triple(k):
        return tuple(map(int, fields[k].split(",")))

    got = (tag, json.loads(fields["data"]), int(fields["cap"]), triple("stage"),
           triple("call"), triple("total"), int(fields["work"]), int(fields["live"]),
           int(fields["refused"]), fields["next"])
    assert got == want, (key, want, got)
    for a, b, c in zip(triple("call"), triple("linked"), triple("public"), strict=True):
        assert a <= b <= c, (key, row)
print(f"{len(rows)} owner requests matched")
