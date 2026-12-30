"""Compare framers on identical owner grants with separately funded transports.

From the repository root after building Lorenz, run
python3 -B experiments/review/owners/compare.py [--lorenz PATH].
Requires wasm2wat. Counts exclude host work, including retaining a dense input.
Declined and overwide reservations return the original owner. A denied call
publishes nothing and leaves its transport credit unspent.
"""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

from replay import PROC, SAMPLE, TARGET, driver, plan, receipt
import source
from owner_compile import quote
from plugin_meter import Module
from plugins import NODE, WABT, engine, invoke, report

LIMIT = 4096
PATHS = ("wide", "decline", "retry", "first")


def cases():
    for fuel, cells in [(93, 10), (130, 11), (93, 12), (93, 11)]:
        yield SAMPLE, fuel, cells, 2
    inputs = [[]]
    for n in (64, 1024, 2047):
        inputs.extend(([1]*n, [0]*n))
    # Both sides of the maximum wire size and both extremes at reader capacity.
    inputs.extend(([0]*2048, [1]*4094, [1]*4095, [1]*LIMIT, [0]*LIMIT))
    for xs in inputs:
        n = len(xs)
        width = n + xs.count(0) + 2
        cut = n + 2 + width
        # At the cut only the second attempt fits. Above the wire limit
        # no cell grant can help, so test with ample room.
        for cells in ([cut+1] if width > LIMIT else [cut-1, cut, cut+1]):
            fuel = n + 3 + plan(xs, cells)[3]
            yield xs, fuel, cells, 2


def rewrite(xs, packet):
    """Translate the manual framer's checked report to the rewrite-v2 wire."""
    if packet is None:
        return None
    path, width, peak, debit, cells, *wire = packet
    if path < 2:
        assert not wire
        tag, cap = 6, len(xs)  # Retain the input owner. Only the footer crosses the boundary.
    else:
        assert len(wire) == width
        tag, cap = 1, width
    # Both results are dense. Both call frames are returned.
    return [*wire, tag, cap, peak, peak-debit, cells, cells-cap-1, 2, 2]


def run(folder, auto, requests, reports):
    label = "owner" if auto else "manual"
    path = PROC if auto else TARGET
    options = ("--owner", "frame", "--upto", LIMIT) if auto else ()
    options += ("--pages", 1)
    wasm = folder / f"{label}.wasm"
    text = invoke("compile", path, wasm, *options)
    assert text == invoke("certify", path, wasm, *options)
    bill = report(text)
    meter = Module(wasm.read_bytes())
    assert bill["pages"] == meter.pages == 1 and meter.caps == [LIMIT]
    quotes = {n: quote(path, wasm, options, n) for n in sorted({len(xs) for xs, *_ in requests})}
    abi = "rewrite-v2" if auto else None
    assert all(q["wordCount"] == 3 and q.get("ownerABI") == abi for q in quotes.values())
    rows, replies, results = [], [], []
    for (xs, *grant), packet in zip(requests, reports, strict=True):
        n = len(xs)
        q = quotes[n]
        outer = [q["source"][key] for key in ("steps", "cells", "frames", "calls")]
        assert outer[2:] == [1, 1]
        args = outer + grant
        guest = q["guest"]
        assert guest["ops"] <= bill["ops"]
        got = meter.run(xs, [n, *args], True, limit=guest["ops"])
        assert got.stack <= guest["stack"] and got.control <= guest["control"]
        paid = packet is not None
        status, sent = (4 if paid else 1), (rewrite(xs, packet) if auto else packet)
        assert (got.status, got.sent) == (status, sent), (label, n, grant)
        if auto and paid and packet[0] < 2:
            assert got.loads == n, (label, n, grant, got.loads)
        rows.append((xs, args, True))
        replies.append(dict(status=status, sent=sent, spent=int(paid), remaining=int(not paid)))
        results.append(got)
    if NODE:
        assert engine(wasm, rows) == replies
    print(f"{label}: {bill['bytes']} bytes, one page, certified maxima {bill['ops']} ops, "
          f"stack {bill['stack']}, control {bill['control']}, observed max {max(r.ops for r in results)} ops")
    for n in (3, LIMIT):
        outer = quotes[n]["source"]
        print(f"  n={n}: transport {outer['steps']}/{outer['cells']}/1/1, "
              f"guest limit {quotes[n]['guest']['ops']} ops")
    return results


def fit(ops, path):
    # Two all-nonzero runs give the input cost. Zeros add escapes.
    a, b = (4095, 4096) if path == "wide" else (64, 1024)
    per_word = (ops[b, 0] - ops[a, 0]) // (b-a)
    per_zero = (ops[b, b] - ops[b, 0]) // b
    fixed = ops[a, 0] - a*per_word
    if all(count == fixed + n*per_word + z*per_zero for (n, z), count in ops.items() if n >= 3):
        return f"{fixed} + {per_word}n + {per_zero}z"
    return "no exact fit"


def compare(folder):
    requests = list(cases())
    # The typed evaluator checks each path, returned owner, peaks and debits.
    reports = [receipt(row, line) for row, line in zip(requests, driver(requests), strict=True)]
    manual, owner = [run(folder, auto, requests, reports) for auto in (False, True)]
    costs = {path: ({}, {}) for path in PATHS}
    print("    n     z  steps/cells/frames     path   manual ops/load/store   owner ops/load/store")
    for (xs, s, c, f), packet, m, o in zip(requests, reports, manual, owner, strict=True):
        n, z = len(xs), xs.count(0)
        path = PATHS[packet[0]] if packet else "denied"
        if packet:
            costs[path][0][n, z], costs[path][1][n, z] = m.ops, o.ops
        grant = f"{s}/{c}/{f}"
        counts = [f"{r.ops}/{r.loads}/{r.stores}" for r in (m, o)]
        print(f"{n:5} {z:5} {grant:>19} {path:>8} {counts[0]:>23} {counts[1]:>22}")
    print("Guest ops fitted to paid samples with n >= 3 (n words, z zeros), manual vs owner")
    for path, (m, o) in costs.items():
        print(f"{path:8} {fit(m, path):22} {fit(o, path)}")
    print(f"{len(requests)} paired requests agreed with the typed evaluator (Node={bool(NODE)})")


if __name__ == "__main__":
    if not __debug__ or not WABT:
        raise RuntimeError("enable Python assertions and install wasm2wat")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lorenz", type=Path, default=source.ROOT / ".lake/build/bin/lorenz")
    source.CLI = parser.parse_args().lorenz.resolve()
    with TemporaryDirectory() as tmp:
        compare(Path(tmp))
