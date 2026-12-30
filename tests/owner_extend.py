"""Check two retained owners against typed execution, Wasm and independent branch prices."""
import argparse
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import source
from owner_compile import quote
from owner_resume import replay
from plugin_meter import MASK
from plugins import NODE, ROOT, WABT, expect, invoke, report

APPEND = ROOT / "lib/append.lorlib"
EXTEND = ROOT / "examples/owners/extend.lorlib"
ORACLE = ROOT / "tests/OwnerExtend.lean"
LIMIT = 8
WIDE = 2**30 - 1 - LIMIT  # two full owners reach exactly 2^31 live cells


def csv(xs):
    return ",".join(map(str, xs)) or "-"


def samples(name, bound):
    # Equal contents still describe two live allocations. Equal destination
    # lengths with different contents must produce the same suffix and cost.
    pairs = [([], []), ([41], []), ([], [MASK]), ([1], [0]),
             ([1, 2], [7, 8, 9]), ([MASK, 0], [7, 8, 9]), ([7, 8, 9], [7, 8, 9]),
             ([1, 2], [7, 8, 9, 10, 11]), ([9]*LIMIT, [MASK, 0, 0, 7, 8, 0, 3, 8])]
    extras = [(0, 0)]
    if bound:
        extras += [(0, bound), (bound, 0), (bound, bound)]
        extras += [(d, s) for d, s in ((1, 0), (2, 4), (3, 2), (4, 1)) if max(d, s) <= bound]
    fresh = bound is None
    for dst, src in pairs:
        d, n = len(dst), len(src)
        stage = d+n+6 if fresh else 0
        for ds, ss in extras:
            old = d+ds
            live = old+n+ss+2
            prefix = [] if fresh else ["--resume", ds, ss]
            meta = [d] if fresh else [ss, d, ds]
            for words in ([[]] if name == "appendAll" else [[0], [8], [MASK]]):
                data = src if not words else [x for x in src if x >= words[0]]
                k = len(data)
                once = 3*n+1 if not words else 5*n+2*k+2
                resize = max(d+k, 2*old) if k > ds else 0
                cutoff = live + resize
                rooms = {live-1, live, cutoff-1, cutoff, MASK}

                def request(steps, cells, frames, expected):
                    args = [steps, cells, frames, *meta, *words]
                    line = [*prefix, csv(dst), csv(src), steps, cells, frames, *words]
                    return " ".join(map(str, line)), expected, src, args

                if fresh:
                    yield request(stage-1, MASK, 2, "staging")
                for room in sorted(rooms):
                    if room < live:
                        yield request(MASK, room, 2, "staging")
                        continue
                    peak, cap, refund = live, old, 0
                    if words and k > 4:
                        # The width check returns before any reservation.
                        suffix, tag, draw = [], 2, once+2
                    elif room < cutoff:
                        # Reservation needs the whole draw, even on refusal.
                        suffix, tag, draw, refund = [], 2, once+4+k+d, k+d
                    else:
                        # Only growth pays a copy. The successful second pass
                        # releases the old capacity, keeping both headers.
                        suffix, tag, draw = data, 1, 2*once+4+k+(d if resize else 0)
                        peak, cap = cutoff, resize or old
                        if resize and room == cutoff:
                            # One more cell enables growth. The exact fuel
                            # for refusal no longer covers this second pass.
                            yield request(stage+once+4+k+d, room, 2, "denied")
                    steps = stage + draw
                    if name == "cacheReadings":
                        tag = 0
                    packet = [*suffix, tag, cap, steps, refund, peak, peak-cap-n-ss-2, 2, 2]
                    yield request(steps, room, 2, packet)
                    yield request(steps-1, room, 2, "denied")
                    yield request(steps, room, 1, "denied")


def typed(path, name, batch):
    run = subprocess.run(["lake", "env", "lean", "--run", ORACLE, path, name],
                         cwd=ROOT, env=dict(os.environ, LEAN_NUM_THREADS="1"),
                         input="".join(row[0]+"\n" for row in batch), text=True,
                         stdout=subprocess.PIPE, check=True, timeout=60)
    for (row, expected, src, args), line in zip(batch, run.stdout.splitlines(), strict=True):
        actual = json.loads(line) if line.startswith("[") else line
        assert actual == expected, (name, row, expected, actual)
        yield src, args, actual if isinstance(actual, list) else None


def check(tmp, name, bound):
    path = APPEND if name == "appendAll" else EXTEND
    cases = list(typed(path, name, list(samples(name, bound))))
    wasm = tmp / f"{name}-{bound}.wasm"
    base = ("--owner", name, "--upto", LIMIT)
    opts = base if bound is None else (*base, "--resume", bound)
    build = invoke("compile", path, wasm, *opts, "--lengths", LIMIT)
    assert build == invoke("certify", path, wasm, *opts, "--lengths", LIMIT)
    quotes = {n: quote(path, wasm, opts, n) for n in sorted({len(xs) for xs, _, _ in cases})}
    for q in quotes.values():
        assert q["ownerABI"] == "extend-v1" and q["ownerLimit"] == LIMIT
        assert ("ownerMaxSpare" not in q if bound is None else q["ownerMaxSpare"] == bound)
        assert q["guest"]["ops"] <= report(build)["ops"]
    invoke("certify", path, wasm, *opts, "--lengths", LIMIT+1, reject=True)

    # Only the source is a reader. Independently bind the private destination
    # length and the spare of each owner, in their guest parameter positions.
    words = next(w for xs, w, p in reversed(cases) if len(xs) == LIMIT and p)
    priced = quote(path, wasm, (*opts, "--words", csv(words)), LIMIT)
    assert priced == dict(quotes[LIMIT], schema="lorenz.plugin.v2", words=words)
    fields = {3: (LIMIT, "destination length")} if bound is None else {
        3: (bound, "spare"), 4: (LIMIT, "destination length"), 5: (bound, "destination spare")}
    for index, (cap, field) in fields.items():
        bad = words.copy()
        bad[index] = cap+1
        expect(f"--words {field} {cap+1} exceeds", invoke(
            "certify", path, wasm, *opts, "--lengths", LIMIT, "--words", csv(bad), reject=True))
    invoke("certify", path, wasm, *opts, "--lengths", LIMIT, "--words", csv(words[:-1]), reject=True)
    return replay(wasm, quotes, cases)


def loose_append():
    # Exercise the original resource-only replacement policy in isolation.
    return APPEND.read_text().replace(
        "    ensures dst.left.contents == dst.contents ++ src.contents\n", "").replace(
        "    ensures dst.left when dst.spare >= src.length && src.length <= 4294967295\n", "").replace(
        "    ensures src.spare == src.spare\n", "")


def replacement(tmp):
    # The public signature pins the same gate even when a provider changes
    # the suffix. Strict replacement must still inspect each emitted word.
    path, old, alias, changed = (tmp / f"{f}.lorlib" for f in ("client", "base", "alias", "changed"))
    stream, proc = loose_append().split("proc appendAll", 1)
    path.write_text('use "base.lorlib";\nexport appendAll;\nproc appendAll' + proc)
    body = stream.replace("export appendAll;", "export copyWords;")
    old.write_text(body)
    alias.write_text(body.replace("for x in", "for sample in").replace("emit dst x;", "emit dst sample;"))
    changed.write_text(body.replace("emit dst x;", "emit dst 3;"))
    for extra in ((), ("--resume", 2)):
        options = ("--owner", "appendAll", "--upto", 4096, *extra)
        strict = (*options, "--replace", old, alias, "--same")
        other = (*options, "--replace", old, changed)
        for opts in (options, strict, other):
            invoke("target", path, *opts)
        expect("cannot prove matching", invoke("target", path, *other, "--same", reject=True))
        wasm = tmp / ("renamed-resumed.wasm" if extra else "renamed.wasm")
        invoke("compile", path, wasm, *strict)
        priced = quote(path, wasm, strict, LIMIT)
        assert priced["ownerABI"] == "extend-v1"
        assert priced["source"] == quote(path, wasm, options, LIMIT)["source"]


def retained(tmp):
    # A valid two-array procedure still needs to preserve the source.
    path = tmp / "different.lorlib"
    body = loose_append().replace("    ensures src.contents == src.contents\n", "")
    path.write_text(body.replace("copyWords(dst, src)", "copyWords(dst, dst)"))
    expect("aliases the mutable target", invoke("check", path, reject=True))
    for changed in (body.replace("copyWords(dst, src)", "copyWords(src, dst)"),
                    body.replace("left dst array;", "push src 9; left dst array;")):
        path.write_text(changed)
        invoke("check", path)
        invoke("target", path, "--owner", "appendAll", "--upto", LIMIT, reject=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lorenz", type=Path, default=ROOT / ".lake/build/bin/lorenz")
    source.CLI = parser.parse_args().lorenz.resolve()
    with TemporaryDirectory() as folder:
        replacement(Path(folder))
        retained(Path(folder))
        count = sum(check(Path(folder), name, bound) for name, bound in [
            ("appendAll", None), ("appendAll", 0), ("appendAll", 4), ("appendAll", WIDE),
            ("filterAppend", None), ("filterAppend", 4), ("cacheReadings", 4)])
    print(f"Checked {count} two-owner requests (Node={bool(NODE)}, WABT meter={bool(WABT)})")
