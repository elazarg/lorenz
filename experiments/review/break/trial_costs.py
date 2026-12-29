"""Input visits on the published trial generators. No classifier or CLI imports."""
from pathlib import Path
import codecs
import random
import runpy

briefs = runpy.run_path(str(Path(__file__).resolve().parents[3] / "trials/05-plugins/briefs.py"))["BRIEFS"]

def invalid_at_utf8(xs):
    decode = codecs.getincrementaldecoder("utf-8")()
    for i, x in enumerate(xs, 1):
        try:
            decode.decode(bytes([x]))
        except ValueError:
            return i
    try:
        decode.decode(b"", final=True)
    except ValueError:
        return len(xs)
    return None

def invalid_at_records(xs):
    i = 0
    while i < len(xs):
        end = i + 1 + xs[i]
        if xs[i] == 0:
            return i + 1
        for k in range(i, min(end + 1, len(xs))):
            if xs[k] > 255:
                return k + 1
        if end >= len(xs):
            return len(xs)
        if xs[end] != sum(xs[i:end]) % 256:
            return end + 1
        i = end + 1
    return None

for task in ("utf8", "records", "distinct"):
    brief = briefs[task]
    cases = []
    for seed in ("shown", "hidden"):
        rng = random.Random(f"{task}/{seed}")
        cases += [[], *(brief["make"](rng)[0] for _ in range(400))]
    if task == "distinct":
        assert all(list(dict.fromkeys(xs)) == brief["model"](xs) for xs in cases)
        before = sum(len(xs)**2 for xs in cases)
        after = sum(sum(xs.index(x)+1 for x in xs) for xs in cases)
        print(f"{task}, {len(cases)} inputs, inner visits {before} -> {after} ({1-after/before:.1%} fewer)")
    else:
        first = invalid_at_utf8 if task == "utf8" else invalid_at_records
        costs = [(len(xs), first(xs)) for xs in cases]
        assert all((i is None) == (brief["model"](xs) is not None)
                   for (_, i), xs in zip(costs, cases, strict=True))
        for subset in ("invalid", "all"):
            pairs = [(n, n if i is None else i) for n,i in costs if i is not None or subset == "all"]
            before,after = map(sum,zip(*pairs))
            print(f"{task}, {len(pairs)} {subset}, visits {before} -> {after} ({1-after/before:.1%} fewer)")
