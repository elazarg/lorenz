"""Compare two certified frequency queries under the same grants and data."""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import source
from plugin_chain import compare
from plugin_meter import MASK, Module
from plugins import EX, NODE, ROOT, WABT, expect, invoke, report

BINS = EX / "frequencies.lor"
SCAN = EX / "frequencies-scan.lor"
LIMITS = (8064, 128)


def answers(events, indexes):
    if any(i >= len(events) for i in indexes):
        return None
    counts = Counter(events)
    return [counts[i] for i in indexes]


def price(src, n, q):
    # The histogram is a private handoff. Rescanning uses only output space.
    if src == BINS:
        return 13*n + 6*q + 19, 2*n + 2*q, n
    return 9*n*q + 12*q + 9, n + 2*q, None


def quote(src, wasm, n, q):
    args = ["certify", src, wasm, "--lengths", f"{n},{q}", "--quote-json"]
    data = json.loads(invoke(*args))
    assert data["lengths"] == [n, q]
    steps, cells, _ = price(src, n, q)
    assert data["source"] == dict(steps=steps, cells=cells, frames=1, calls=1)
    # Worst-case visits in the current emitted loops. Compare these with
    # measured visits below, including branches that skip an increment.
    ops = 60*n + 33*q + 120 if src == BINS else (22*n + 39)*q + 71
    assert data["guest"]["ops"] == ops
    assert data["guest"]["frames"] == (2 if src == BINS else 1)
    return data


def replay(src, meter, bill, wasm, rows, replies):
    samples = [([], []), ([], [0]), ([MASK], []), ([0], [0]),
               ([0, 3, 0, 1], [3, 0, 0]), ([1, 1, MASK, 1], [3, 0, 0]),
               ([0, 3, 0, 1], [3, 4, 0]), ([1, 1, 2, 1], [0, MASK, 2])]
    # Repeated zero queries hit every event in one population and just
    # one event in the other. The length-only quotes must be identical.
    samples += [(xs, [0]*q) for q in range(1, 5) for xs in ([0]*64, list(range(64)))]
    visits = {}
    for events, indexes in samples:
        n, q = len(events), len(indexes)
        payload = answers(events, indexes)
        for r, reads in compare(src, wasm, (), meter, bill, rows, replies, [events, indexes],
                                [], price(src, n, q), payload, full=events == [0, 3, 0, 1],
                                pending=src == BINS):
            if src == BINS:
                hits = sum(v < n for v in events)
                valid = sum(i < n for i in indexes)
                assert r.loads == 2*n + hits + q + valid
                assert r.stores == n + hits + valid
                assert [a for k, a in reads if k == 2] == [4*i for i in indexes if i < n]
            else:
                assert (r.loads, r.stores) == (q*(n+1), q)
            if n == 64:
                kind = "equal" if len(set(events)) == 1 else "distinct"
                visits[q, kind] = r.ops
    return visits


# An exact-length certificate can serve many unrelated payloads. Reuse
# each instance and require every denial to precede the first element read.
HOST = """
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {loadCertified} from './tools/plugin.mjs'
const [path, source] = process.argv.slice(1)
const bytes = readFileSync(path)
const {quotes, rows, replies} = JSON.parse(readFileSync(0, 'utf8'))
const runs = new Map()
for (const [j, [inputs, args, ack]] of rows.entries()) {
  const lengths = inputs.map(xs => xs.length)
  const key = lengths.join(',')
  if (!runs.has(key)) {
    const run = loadCertified(bytes, source, lengths, ['--pages', '1'])
    assert.deepEqual(run.quote, quotes[key])
    runs.set(key, run)
  }
  const expected = replies[j]
  if (expected.status === 0) {
    for (const xs of inputs) {
      if (xs.length) Object.defineProperty(xs, 0, {get() { throw Error('premature staging') }})
    }
  }
  const offered = []
  const result = runs.get(key)(inputs, args, data => { offered.push(data); return ack })
  assert.deepEqual(result, expected)
  assert.deepEqual(offered, expected.spent ? [expected.sent] : [])
}
"""


def grants(src, rows, replies):
    # Both plans fit the same physical page. The smaller step grant and
    # smaller cell grant belong to different plans and cannot be combined.
    n, q = LIMITS
    hs, hc, _ = price(BINS, n, q)
    ss, sc, _ = price(SCAN, n, q)
    assert (hs, hc, ss, sc) == (105619, 16384, 9291273, 8320)
    events = [0]*(n-1) + [n-1]
    indexes = [n-1, 0, n-1, 1]*(q//4)
    for steps, cells, allowed in [(hs, hc, (BINS,)), (ss, sc, (SCAN,)),
                                  (ss, hc, (BINS, SCAN)), (hs, sc, ()),
                                  (hs-1, hc, ()), (ss, sc-1, ())]:
        ok = src in allowed
        rows.append(([events, indexes], [steps, cells, 1, 1], True))
        replies.append(dict(status=4 if ok else 0, sent=answers(events, indexes) if ok else None,
                            spent=int(ok), remaining=int(not ok)))
    # All events lie outside the bin domain. No earlier count may survive.
    rows.append(([[MASK]*n, indexes], [ss, hc, 1, 1], False))
    replies.append(dict(status=3, sent=[0]*q, spent=1, remaining=0))


def check(tmp, src):
    wasm = tmp / (src.stem + ".wasm")
    text = invoke("compile", src, wasm, "--pages", 1)
    assert text == invoke("certify", src, wasm, "--pages", 1)
    bill = report(text)
    assert bill["pages"] == 1 and bill["bytes"] == wasm.stat().st_size
    meter = Module(wasm.read_bytes()) if WABT else None
    rows, replies = [], []
    visits = replay(src, meter, bill, wasm, rows, replies)
    grants(src, rows, replies)
    shapes = {tuple(map(len, inputs)) for inputs, _, _ in rows}
    shapes.update([(0, 128), (8064, 0)])
    quotes = {f"{n},{q}": quote(src, wasm, n, q) for n, q in sorted(shapes)}
    assert quotes["8064,128"]["guest"]["ops"] == bill["ops"]
    # The smaller guest ceiling changes hands between two and three queries.
    for lengths in ("64,2", "64,3"):
        bound = quotes[lengths]["guest"]["ops"]
        args = ["certify", src, wasm, "--lengths", lengths, "--request-ops"]
        invoke(*args, bound)
        expect("--request-ops allows", invoke(*args, bound-1, reject=True))
    for raw in ("8065,0", "0,129"):
        expect("exceeds plugin limit", invoke("certify", src, wasm, "--lengths", raw, reject=True))
    if NODE:
        subprocess.run([NODE, "--input-type=module", "-e", HOST, wasm, src],
                       input=json.dumps(dict(quotes=quotes, rows=rows, replies=replies)),
                       cwd=ROOT, text=True, check=True, timeout=20,
                       env=dict(os.environ, LORENZ=str(source.CLI)))
    return visits


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lorenz", type=Path, default=ROOT / ".lake/build/bin/lorenz")
    source.CLI = parser.parse_args().lorenz.resolve()
    with TemporaryDirectory() as folder:
        bins = check(Path(folder), BINS)
        scan = check(Path(folder), SCAN)
    if WABT:
        # Two queries already favor the histogram in source steps. The guest
        # crossover is at three queries for equal events, four for distinct.
        assert price(SCAN, 64, 1)[0] < price(BINS, 64, 1)[0]
        assert price(BINS, 64, 2)[0] < price(SCAN, 64, 2)[0]
        for key, first in [("equal", 3), ("distinct", 4)]:
            wins = [q for q in range(1, 5) if bins[q, key] < scan[q, key]]
            assert wins == list(range(first, 5))
            print(f"64 {key} events and 3 queries, histogram {bins[3, key]} guest ops, "
                  f"rescan {scan[3, key]}")
    print(f"Checked frequency grants and publication (Node={bool(NODE)}, WABT={bool(WABT)})")
