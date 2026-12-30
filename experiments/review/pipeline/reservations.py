"""Measure today's source passes, then simulate other grants. See RESERVATIONS.md."""
from collections import Counter
from dataclasses import dataclass
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from check import BASE, ENTRY, FAST, FRAMED, args, decode, payout, wire
from plugin_csv import SOURCE, check_sent, oracle as column
from plugin_records import CSV, paths
from plugins import EX, expect, invoke

RULES = ("current", "static", "claim", "stale", "zero", "late", "metered")
PERCENT = (25, 50, 75, 90)


@dataclass
class Case:
    shape: str
    n: int
    policy: int | None  # None for a CSV request
    m: int | None       # None if producer rejected
    valid: bool
    stale: bool
    first_work: int
    work: int

    @property
    def width(self):
        return self.n + int(self.policy is None)

    def quote(self, length=None, extra=0):
        # Keep the whole producer scratch. None requests the first stage alone.
        n, p = self.n, self.policy
        steps = 77*n + 61 if p is None else 8*n + 9
        cells = n + (p or 0) + self.width
        if length is not None:
            b = length
            steps += 25*b + 17 if p is None else 21*b*b + 10*b*p + 37*b + 31
            cells += b
        return steps + extra, cells


def trace(src, readers, words, grant, sent, status, *options):
    calls = int(status != 2)
    spent = int(status in (3, 4))
    text = invoke("trace", src, *args(readers), *grant, 1, calls, *words, *options)
    check_sent(text, dict(status=status, sent=None if sent is None else list(sent),
                          spent=spent, remaining=calls - spent))
    work, cells = map(int, re.search(r"work=(\d+) cells=(\d+)", text).groups())
    assert work <= grant[0] and cells <= grant[1]
    return work


def measure(source, shape, raw, policy=None, total=None, stale=False, probe=False):
    if policy is None:
        producer, params = SOURCE, [2, 1]
        inputs, words = [raw], [*params, CSV]
        middle = column(raw, *params)
        answer = None if middle is None else paths(middle, CSV)
    else:
        producer, params = ENTRY, []
        inputs, words = [raw, policy], [total]
        middle = decode(raw)
        answer = None if middle is None else payout(middle, policy, total)

    c = Case(shape, len(raw), None if policy is None else len(policy),
             None if middle is None else len(middle), answer is not None, stale, 0, 0)
    # Current standalone producer charges two extra steps when it publishes.
    a, _ = c.quote()
    c.first_work = trace(producer, [raw], params, (a+2, c.n+c.width),
                         middle, 1 if middle is None else 4) - 2*int(middle is not None)
    full = c.quote(c.width)
    expect(f"steps<={full[0]} cells<={full[1]} frames<=1", invoke("price", source, *map(len, inputs)))
    c.work = trace(source, inputs, words, full, answer, 4 if c.valid else 1)
    assert c.first_work <= a and c.work <= c.quote(c.m)[0]
    if middle is None:
        assert c.first_work == c.work
    else:
        assert c.m <= max(0, c.n - 2)
    if probe:
        assert trace(source, inputs, words, full, None, 2) == c.work - 1
        assert trace(source, inputs, words, full, answer, 3, "--refuse") == c.work
        assert trace(source, inputs, words, (full[0]-1, full[1]), None, 0) == 0
        ample = (2**32-1, 2**32-1)
        assert simulate(c, "claim", ample, claim=c.width+1) == ("denied", 0)
        assert simulate(c, "claim", ample, claim=c.m+1) == ("mismatch", c.first_work+4)
    return c


def payouts():
    for i, count in enumerate((2, 8, 32, 96)):
        ids = list(range(1, count+1))
        for j, (name, keys) in enumerate([("distinct", ids), ("mixed", [k if k%2 else 0 for k in ids]),
                                          ("zero-id", [0]*count)]):
            raw = wire([v for k in keys for v in (k, 1)])
            caps = [v for k in dict.fromkeys(keys) for v in (k, keys.count(k))]
            for wide in (0, 1):
                table = [999, 1] * (wide * (256 - len(caps)//2)) + caps
                yield measure(FRAMED, name, raw, table, count,
                              stale=i == (2*j+wide)%4, probe=i == j == wide == 0)
        yield measure(FRAMED, "tail", raw + [0], caps, count)
        yield measure(FRAMED, "escape", raw[:-2] + [0, 9, 0, 1], caps, count)
        yield measure(FRAMED, "total", raw, caps, count+1)
        yield measure(FRAMED, "cap", raw, [], count)


def manifests(src):
    for i, count in enumerate((1, 4, 8, 16)):
        header = b"id,path,note\n"
        for j, name in enumerate(("long-path", "quoted", "long-note")):
            rows = []
            for k in range(count):
                suffix = ".csv" if k%2 == 0 else ".txt"
                path = ["a"*80, "a,b\nc", "a"][j] + str(k) + suffix
                if j == 1:
                    path = f'"{path}"'
                note = "x" * [1, 12, 180][j]
                rows.append(f"{k},{path},{note}".encode())
            data = header + b"\n".join(rows)
            for lf in (0, 1):
                yield measure(src, name, data + b"\n"*lf, stale=i == (2*j+lf)%4, probe=i == j == lf == 0)
        yield measure(src, "quote", data + b'\n1,"')
        yield measure(src, "ragged", data + b"\n1,a")
        yield measure(src, "first-empty", header + b"1,,x\n" + data[len(header):])
        yield measure(src, "last-empty", data + b"\n1,,x")


def simulate(c, rule, grant, fee=4, claim=None):
    def fits(size):
        return size[0] <= grant[0] and size[1] <= grant[1]

    extra, b = 0, c.width
    if rule == "static":
        b = max(0, c.n - 2)
    elif rule in ("claim", "stale", "zero"):
        b = (c.m or 0) if claim is None else claim
        if rule == "stale" and c.stale:
            b -= 1
        if rule == "zero":
            b = 0
        extra = fee
    elif rule in ("late", "metered"):
        b, extra = None, 2*fee
    if (b is not None and not 0 <= b <= c.width) or not fits(c.quote(b, extra)):
        return "denied", 0
    if c.m is None:
        return "invalid1", c.first_work
    if rule in ("late", "metered"):
        steps, cells = c.quote(c.m, extra)
        if rule == "metered":  # Exploratory sensitivity, after the original comparison.
            steps -= c.quote()[0] - c.first_work
        if not fits((steps, cells)):
            return "short", c.first_work + extra
    if rule in ("claim", "stale", "zero") and b != c.m:
        return "mismatch", c.first_work + extra
    return ("report" if c.valid else "invalid2"), c.work + extra


def summarize(rows, rule, fee=4):
    wins, joint, nonreports = Counter(), Counter(), Counter()
    for c in rows:
        full = c.quote(c.width)
        status, work = simulate(c, rule, full, fee)
        assert work <= full[0]
        if (rule == "stale" and c.stale) or (rule == "zero" and c.m):
            assert status == "mismatch"
        else:
            assert status == ("report" if c.valid else "invalid1" if c.m is None else "invalid2")
        for frac in PERCENT:
            s, r = full
            for axis, grant in [("steps", (s*frac//100, r)), ("cells", (s, r*frac//100)),
                                ("both", (s*frac//100, r*frac//100))]:
                result, cost = simulate(c, rule, grant, fee)
                assert cost <= grant[0] and ((result == "denied") == (cost == 0))
                if result == "report":
                    assert c.valid
                    wins[axis] += 1
                    if axis == "both":
                        wins[frac] += 1
                if axis == "both":
                    joint[result] += 1
                    if result != "report":
                        nonreports[result] += cost
    return wins, joint, nonreports


def report(name, rows):
    assert len(rows) == 40 and sum(c.valid for c in rows) == 24
    assert sum(c.m is None for c in rows) == 8 and sum(c.stale for c in rows) == 6
    def total(charges):
        return tuple(map(sum, zip(*charges)))

    print(name, "valid totals (steps, cells) by shape: current / static / exact before checking")
    valid = [c for c in rows if c.valid]
    for shape in [*dict.fromkeys(c.shape for c in valid), "all"]:
        group = [c for c in valid if shape == "all" or c.shape == shape]
        print(shape, total(c.quote(c.width) for c in group), total(c.quote(c.n-2) for c in group),
              total(c.quote(c.m) for c in group))
    print("rule | reports steps/cells/joint | joint by % | denied invalid1 invalid2 mismatch short"
          " | paid invalid steps / mismatch or short steps")
    for rule in RULES:
        wins, joint, cost = summarize(rows, rule)
        print(rule, "|", wins["steps"], wins["cells"], wins["both"], "|",
              *(wins[f] for f in PERCENT), "|",
              *(joint[k] for k in ("denied", "invalid1", "invalid2", "mismatch", "short")), "|",
              cost["invalid1"]+cost["invalid2"], cost["mismatch"]+cost["short"])
        if rule in ("claim", "late"):
            w, j, _ = summarize(rows, rule, 0)
            print("  free comparisons, joint reports/shortfalls:", w["both"], j["short"])


def controls(tmp):
    # Same public width and price, but the provider need not strip a terminator.
    alt = tmp / "echo.lorlib"
    alt.write_text("""export decodeFrame;
stream decodeFrame(mut array dst, array wire) returns word budget steps 8*n + 7 width n {
  for x in wire { emit dst x; }
  return 1;
}
""")
    expect("identical admission gates", invoke("relink", FRAMED, BASE, alt))
    raw = [1, 2, 0, 1]
    trace(FRAMED, [raw, raw], [3], (716, 16), None, 1)
    trace(FRAMED, [raw, raw], [3], (716, 16), raw, 4, "--replace", BASE, alt)
    trace(SOURCE, [b"x.csv"], [1, 0], (448, 11), b"x.csv\0", 4)

    # Refunding earlier work can make a later gate depend on the provider.
    batch = [2, 4, 2, 2]
    row = measure(FRAMED, "repeat", wire(batch), [2, 6], 6)
    results = []
    for swap in [(), ("--replace", BASE, FAST)]:
        row.first_work = trace(ENTRY, [wire(batch)], [], (59, 12), batch, 4, *swap) - 2
        row.work = trace(FRAMED, [wire(batch), [2, 6]], [6], row.quote(row.width), [2, 6], 4, *swap)
        results.append((row.first_work, simulate(row, "metered", (644, 18))[0]))
    print("metered example at 644 steps and 18 cells:", results)
    assert results == [(41, "report"), (45, "short")]


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        tmp = Path(folder)
        controls(tmp)
        manifest = tmp / "manifest.lor"
        (tmp / "paths.lorlib").write_bytes((EX.parents[1] / "lib/paths.lorlib").read_bytes())
        csv = SOURCE.read_text().split("\nplugin ")[0]
        manifest.write_text('use "paths.lorlib";\n' + csv +
                            "\nplugin csvColumn upto 4096 then keepPaths publish with quota(Calls);")
        report("payout", list(payouts()))
        report("manifest", list(manifests(manifest)))
