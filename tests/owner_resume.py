"""Compare fresh and carried ownership against typed calls and raw Wasm receipts."""
import argparse
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import source
from owner_compile import DRIVER, LOG, quote
from owner_stream import FRAME, plan, result
from owner_swap import FAST, OLD, SWAP
from owner_transform import model as rewrite
from plugin_chain import grants
from plugin_meter import MASK, Module
from plugins import NODE, ROOT, WABT, engine, expect, invoke, report

LIB = DRIVER / "cases.lorlib"
DIRECT = LOG / "direct.lorlib"
LIMIT = 16
MAX_SPARE = MASK - LIMIT - 1  # room for the header at the longest input


def model(name, xs, words, spare, cells, fast):
    """Initialized result, tag, capacity and the three peak/refund pairs."""
    n = len(xs)
    extra = spare or 0
    cap = n + extra
    prior = cap + 1
    start = n + 3 if spare is None else 0
    if cells < prior:
        return None

    if name == "frame":
        # The spare stays occupied through both attempts. A fresh result
        # releases it, while a retained input still owns the whole allocation.
        data, once = plan(name, xs, words)
        if fast:
            once -= 2 + 4*n
        p = result(name, xs, data, once, 4096, cells-extra)
        if p is None:
            return None
        p[-6] += start - (n+3)
        p[-4] += extra
        if p[-8] == 2:
            p[-7] += extra
        else:
            p[-3] += extra
        return p

    if name == "encodeFrom":
        # Delta coding rewrites the initialized prefix without changing capacity.
        p = rewrite(name, xs, words[0], cells)
        p[-7], p[-4] = cap, prior
        p[-6] += start - (n+3)
        return p

    if name == "insort_right":
        # One free cell suffices. The same insertion scan runs but pays no copy.
        p = rewrite(name, xs, words[0], MASK if extra else cells)
        p[-6] += start - (n+3)
        if extra:
            p[-7], p[-6], p[-4], p[-3] = cap, p[-6]-n, prior, 0
        return p

    peak = prior

    def receipt(data, tag, steps, refund=0, frames=1):
        return [*data, tag, cap, start+steps, refund, peak, peak-cap-1, frames, frames]

    if name == "appendPair":
        # A refused second push returns the committed first word on the right.
        data, copied = xs.copy(), 0
        for i, x in enumerate(words):
            if len(data) == cap:
                new = max(1, 2*cap)
                if cap + 1 + new > cells:
                    debit = 13 + copied if i else 7
                    return receipt(data, 2, debit+cap, cap, 2)
                peak = max(peak, cap+1+new)
                copied += cap
                cap = new
            data.append(x)
        return receipt(data, 1, 15+copied, frames=2)

    cancel = name == "preallocate"
    width = 1 if cancel else words[0]
    if width > 4:
        return receipt(xs, 2, 6)
    copy = 0
    if width > extra:
        new = max(n+width, 2*cap)
        if prior + new > cells:
            if cancel:
                return receipt(xs, 0, 4+n, 1+n)
            # The trailing branch can consume some of the refunded work.
            draw = max(8, 4+n+width)
            return receipt(xs, 2, draw, draw-8)
        copy, peak, cap = n, prior+new, new
    if cancel:
        return receipt(xs, 0, 4+copy, 1)
    return receipt(xs + [words[1]]*width, 1, 9+copy+width)


def samples(name, bound, fast=False):
    spares = [None] if bound is None else range(bound+1)
    if bound == MAX_SPARE:
        spares = [0, 1, 2**31, bound]
    for xs in ([], [1], [42, 0, 7], list(range(LIMIT))):
        n = len(xs)
        params = {"appendSamples": [[k, MASK] for k in (0, 2, 4, 5, MASK)],
                  "appendPair": [[11, MASK]], "preallocate": [[]],
                  "insort_right": [[2], [MASK]], "encodeFrom": [[MASK]], "frame": [[]]}[name]
        for spare in spares:
            cap = n + (spare or 0)
            for words in params:
                # Exercise the exact grant on each branch, then take away
                # one step or one frame while leaving the cell decision fixed.
                if name == "frame":
                    cut = cap + 2 + len(plan(name, xs, words)[0])
                else:
                    width = words[0] if name == "appendSamples" else 1
                    cut = cap + 1 + max(n+min(4, width), 2*cap)
                rooms = {cap, cap+1, cut-1, cut, cut+1, MASK}
                if name == "frame":
                    rooms.update((cap+2, cap+3))
                if name == "appendPair":
                    second = 1 + 3*(n+1)
                    rooms.update((second-1, second))
                for cells in sorted(c for c in rooms if c <= MASK):
                    p = model(name, xs, words, spare, cells, fast)
                    args = words if spare is None else [spare, *words]
                    if p is None:
                        yield xs, [MASK, cells, MASK, *args], None
                    else:
                        s, f = p[-6], p[-2]
                        yield xs, [s, cells, f, *args], p
                        yield xs, [s-1, cells, f, *args], None
                        yield xs, [s, cells, f-1, *args], None


def typed(path, name, bound, cases):
    lines = []
    for xs, (s, c, f, *args), _ in cases:
        prefix = [] if bound is None else ["--resume", args.pop(0)]
        lines.append(" ".join(map(str, [*prefix, name, ",".join(map(str, xs)) or "-", s, c, f, *args])))
    run = subprocess.run(["lake", "env", "lean", "--run", DRIVER / "Run.lean", path],
                         cwd=ROOT, env=dict(os.environ, LEAN_NUM_THREADS="1"),
                         input="\n".join(lines)+"\n", text=True, stdout=subprocess.PIPE,
                         check=True, timeout=60)
    for (xs, args, packet), line in zip(cases, run.stdout.splitlines(), strict=True):
        n = len(xs)
        start = [n+3, n+1, 0] if bound is None else [0, n+args[3]+1, 0]
        if packet is None:
            gate = "staging" if args[0] < start[0] or args[1] < start[1] else "call"
            assert line.startswith(f"denied {gate} "), (name, xs, args, line)
            continue
        tag, *fields = line.split()
        d = dict(x.split("=") for x in fields)
        assert list(map(int, d["stage"].split(","))) == start
        s, c, f = map(int, d["total"].split(","))
        got = [*json.loads(d["data"]), ("array", "left", "right").index(tag),
               int(d["cap"]), s, s-int(d["work"]), c, c-int(d["live"]), f, f]
        assert got == packet, (name, xs, args, packet, got)


def wire(abi, xs, packet):
    if abi == "append-v1":
        assert packet[:len(xs)] == xs
        return packet[-8:] + packet[len(xs):-8]
    if abi == "rewrite-v2" and packet[-8] == 2:
        assert packet[:-8] == xs
        return [6, *packet[-7:]]
    return packet


def replay(wasm, quotes, cases):
    meter = Module(wasm.read_bytes()) if WABT else None
    rows, replies, tried = [], [], set()
    for xs, words, packet in cases:
        n = len(xs)
        q = quotes[n]
        price, guest, abi = q["source"], q["guest"], q["ownerABI"]
        assert q["wordCount"] == len(words) and price["frames"] == 1
        key = (packet[-8] if packet else None, bool(xs))
        for work, room, depth, calls, ack in grants(price["steps"], price["cells"], key not in tried):
            outer = [work, room, depth, calls]
            short = next((k for k, v in zip(("steps", "cells", "frames"), outer)
                          if v < price[k]), None)
            status = 0 if short else 1 if packet is None else 2 if not calls else 4 if ack else 3
            sent = wire(abi, xs, packet) if status >= 3 else None
            spent = int(sent is not None)
            rows.append((xs, outer + words, ack))
            replies.append(dict(status=status, sent=sent, spent=spent, remaining=calls-spent))
            if meter:
                reads, writes = [], []
                got = meter.run(xs, [n, *outer, *words], ack, limit=guest["ops"],
                                reads=reads, writes=writes)
                assert (got.status, got.sent) == (status, sent), (wasm.name, rows[-1], got, sent)
                assert got.stack <= guest["stack"] and got.control <= guest["control"]
                if short:
                    assert not reads and not writes and got.ops <= guest["denialOps"][short]
                if spent:
                    assert reads == ([] if abi == "append-v1" else [(0, 4*i) for i in range(n)])
                    assert set(writes) >= {meter.scratch + 4*i for i in range(len(sent))}
        tried.add(key)
    if NODE:
        for row, actual, expected in zip(rows, engine(wasm, rows), replies, strict=True):
            assert actual == expected, (wasm.name, row, actual, expected)
    return len(rows)


def check(tmp, path, name, bound, fast=False):
    cases = list(samples(name, bound, fast))
    ref = path
    if fast:
        provider = tmp / "provider.lorlib"
        provider.write_bytes(FAST.read_bytes())
        ref = tmp / "client.lorlib"
        ref.write_text(path.read_text().replace("../../lib/framing.lorlib", provider.name))
    typed(ref, name, bound, cases)

    wasm = tmp / f"{name}-{bound}{'-fast' if fast else ''}.wasm"
    base = ("--owner", name, "--upto", LIMIT)
    opts = base if bound is None else (*base, "--resume", bound)
    if fast:
        opts += SWAP
    text = invoke("compile", path, wasm, *opts)
    assert text == invoke("target", path, *opts) == invoke("certify", path, wasm, *opts)
    quotes = {n: quote(path, wasm, opts, n) for n in sorted({len(xs) for xs, _, _ in cases})}
    abi = {"frame": "rewrite-v2", "insort_right": "rewrite-v1",
           "encodeFrom": "rewrite-v1"}.get(name, "append-v1")
    for q in quotes.values():
        assert q["ownerABI"] == abi and q["guest"]["ops"] <= report(text)["ops"]
        assert ("ownerMaxSpare" not in q if bound is None else q["ownerMaxSpare"] == bound)
    if bound is not None:
        expect(f"spare<={bound}", text)
        invoke("certify", path, wasm, *base, reject=True)
        words = next(w.copy() for _, w, p in reversed(cases) if p is not None)
        priced = quote(path, wasm, (*opts, "--words", ",".join(map(str, words))), LIMIT)
        assert priced == dict(quotes[LIMIT], schema="lorenz.plugin.v2", words=words)
        words[3] = bound+1
        expect("exceeds --resume limit", invoke("certify", path, wasm, *opts, "--lengths",
               LIMIT, "--words", ",".join(map(str, words)), reject=True))
    if fast:
        alias = tmp / "alias.lorlib"
        alias.write_text(OLD.read_text().replace("dst", "wire"))
        original = tmp / f"{name}-{bound}.wasm"
        ordinary = (*base, "--resume", bound)
        invoke("certify", path, original, *ordinary, "--replace", OLD, alias, "--same")
        expect("cannot prove identical admission", invoke("target", path, *opts, "--same", reject=True))
        invoke("certify", path, original, *opts, reject=True)
    return replay(wasm, quotes, cases)


def bounds(tmp):
    base = ("--owner", "encodeFrom", "--upto", LIMIT)
    for options, error in (
        (("--resume", 1), "--resume requires --owner"),
        ((*base, "--resume", 0, "--resume", 1), "duplicate --resume"),
        ((*base, "--resume", -1), "nonnegative"),
        ((*base, "--resume", MASK+1), "32 bits"),
    ):
        expect(error, invoke("target", LIB, *options, reject=True))
    # The preceding profile filled all 32 bits of the initial cell gate.
    # One more spare cell would wrap the largest allowed occupancy.
    invoke("target", LIB, *base, "--resume", MAX_SPARE+1, reject=True)
    wasm = tmp / f"encodeFrom-{MAX_SPARE}.wasm"
    invoke("certify", LIB, wasm, *base, "--resume", MAX_SPARE-1, reject=True)
    expect("expects 5 word arguments", invoke("certify", LIB, wasm, *base, "--resume", MAX_SPARE,
           "--lengths", 3, "--words", "100,100,2,1", reject=True))


def relay(tmp):
    """Consume the first raw receipt's capacity and refund in a second call."""
    if not WABT:
        return
    xs = [1, 2, 3]

    def run(path, name, bound, *args):
        wasm = tmp / f"{name}-{bound}.wasm"
        opts = ("--owner", name, "--upto", LIMIT)
        if bound is not None:
            opts += ("--resume", bound)
        q = quote(path, wasm, opts, len(xs))
        outer = [q["source"][k] for k in ("steps", "cells", "frames", "calls")]
        return Module(wasm.read_bytes()).run(xs, [len(xs), *outer, *args], limit=q["guest"]["ops"])

    first = run(LIB, "preallocate", None, 23, 10, 1)
    assert first.sent == [0, 6, 13, 1, 10, 3, 1, 1]
    _, cap, peak, refund, *_ = first.sent
    steps, spare = 23 - peak + refund, cap - len(xs)
    tail = [10, 1, spare, 2, 99]
    assert run(DIRECT, "appendSamples", 4, steps-1, *tail).status == 1
    assert run(DIRECT, "appendSamples", 4, steps, *tail).sent == [1, 6, 11, 0, 7, 0, 1, 1, 99, 99]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lorenz", type=Path, default=ROOT / ".lake/build/bin/lorenz")
    source.CLI = parser.parse_args().lorenz.resolve()
    with TemporaryDirectory() as folder:
        total = sum(check(Path(folder), *profile) for profile in (
            (LIB, "preallocate", None), (LIB, "preallocate", 0), (LIB, "preallocate", 4),
            (LIB, "appendPair", 4), (DIRECT, "appendSamples", 4), (LIB, "insort_right", 4),
            (LIB, "encodeFrom", MAX_SPARE), (FRAME, "frame", 4), (FRAME, "frame", 4, True)))
        bounds(Path(folder))
        relay(Path(folder))
    print(f"Checked {total} fresh and resumed owner calls (Node={bool(NODE)}, WABT meter={bool(WABT)})")
