"""Check read-only library calls from streams against Python, WABT and Node."""
import argparse
from bisect import bisect_left, bisect_right
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import plugin_readers
import source
from plugin_chain import compare
from plugin_meter import MASK
from plugin_readers import compile_checked, compare_meter, node, wire
from plugins import EX, NODE, ROOT, WABT, engine, expect, invoke

RANGES = EX / "ranges.lor"
SEARCH = ROOT / "lib/search.lorlib"


def counts(times, lows, highs):
    if len(lows) != len(highs) or times != sorted(times):
        return None
    return [max(0, bisect_right(times, b) - bisect_left(times, a)) for a, b in zip(lows, highs)]


def price(readers):
    lengths = list(map(len, readers))
    n = max(lengths)
    # Two argument reads, dispatch and the published 8*bits(n)+29,
    # plus two advances and an emission. The sortedness scan costs 10*n.
    return 10*n + n*(8*n.bit_length() + 36) + 16, sum(lengths) + n, None


def ranges(tmp):
    wasm = tmp / "ranges.wasm"
    meter, bill = compile_checked(RANGES, wasm, 3, limit=4096)
    rows, replies = [], []
    for times, lows, highs in [
            ([0, 0, 2, 2, 2, 1 << 31, MASK, MASK], [0, 2, 2, 3, 1 << 31, MASK],
             [0, 2, MASK, 2, MASK, MASK]),
            ([0, 1], [2, 0], [2, MASK]),  # Stale suffix from the previous invocation.
            ([], [0, MASK], [MASK, MASK]), ([], [], []), ([1, 2], [], []),
            ([7], [7, 8, 0, 1], [7, 8, 7, MASK]),
            ([1, 3, 2, 9], [1, 2], [3, 4]),
            ([5, 6], [0, 5], [6]), ([5, 6], [5], [5, 6])]:
        readers = [times, lows, highs]
        pairs = min(len(lows), len(highs))
        for r, reads in compare(RANGES, wasm, (), meter, bill, rows, replies, readers, [],
                                price(readers), counts(*readers), full=len(times) == 8):
            assert r.stores == pairs
            assert [(k, i) for k, i in reads if k] == [(k, 4*j) for j in range(pairs) for k in (1, 2)]
            assert r.loads <= len(times) + 2*pairs*(1 + len(times).bit_length())

    # Admission at n=4 costs 296. Actual calls charge the one-word table.
    trace = invoke("trace", RANGES, "--wasm", wasm, "7", "--reader", "7,8,0,1",
                   "--reader", f"7,8,7,{MASK}", 296, 13, 1, 1)
    expect("work=199 cells=13 frames=1", trace)
    expect("steps<=614416 cells<=16384", invoke("price", RANGES, 4096, 4096, 4096))
    if NODE:
        # Fill every word in the page, then reuse the instance with an empty table.
        times = [i//2 for i in range(4092)] + [1 << 31, 1 << 31, MASK, MASK]
        lows = times[::-1]
        for readers in ([times, lows, [min(MASK, x+1) for x in lows]], [[], [0], [MASK]]):
            rows.append((readers, [*price(readers)[:2], 1, 1], True))
            replies.append(dict(status=4, sent=counts(*readers), spent=1, remaining=0))
        assert engine(wasm, rows) == replies


SCOPES = """use "search.lorlib";
stream probe(mut array out, array queries, array sorted_words, word lower) returns word steps infer {
  let left = 13;
  let position = 14;
  let count = 0;
  for item in queries {
    call closed_interval_count(sorted_words, item, item + lower) into count;
    emit out count;
    call has_exactly(sorted_words, item, count) into count;
    emit out count;
    emit out item;
  }
  emit out left;
  emit out position;
  emit out lower;
  return 1;
}
plugin probe upto 8 publish with quota(Calls);
"""


def scopes(tmp):
    # The caller's lower must remain visible while evaluating item + lower.
    # The second call reads its own destination and declares a local count.
    src, old, new = (tmp / name for name in ("probe.lor", "search.lorlib", "new.lorlib"))
    src.write_text(SCOPES)
    old.write_text(SEARCH.read_text())
    names = r"\b(sorted_words|key|item|position|lower|upper|left|right|count|expected)\b"
    new.write_text(re.sub(names, r"fresh_\1", old.read_text()))
    expect("identical admission gates", invoke("relink", src, old, new))
    readers = [[2, 3, 4, MASK], [2, 2, 3, 5, 5, MASK]]
    sent = [3, 0, 2, 1, 1, 3, 2, 0, 4, 0, 0, MASK, 13, 14, 1]
    args = [MASK, MASK, 1, 1, 1]
    for extra in ((), ("--replace", old, new)):
        wasm = tmp / ("renamed.wasm" if extra else "probe.wasm")
        meter, bill = compile_checked(src, wasm, 2, extra, limit=8)
        text = invoke("trace", src, "--wasm", wasm, *wire(readers), *args, *extra)
        expect("status=4 sent=" + json.dumps(sent, separators=(",", ":")), text)
        compare_meter(meter, bill, readers, args, True, 4, sent, text)
        if NODE:
            assert node(wasm, *wire(readers), *args, "--certify", src, *extra)["sent"] == sent


def signatures(tmp):
    src = tmp / "signatures.lor"
    client = """stream ask(mut array dst, array xs) returns word steps infer {
  let result = 0;
  call query(xs) into result;
  emit dst result;
  return 1;
}
plugin ask upto 8 publish with quota(Calls);
"""
    for signature, reason in [
            ("mut array a) returns word { return 1; }", "requires a read-only array"),
            ("array a, array b) returns word { return 1; }", "must take exactly one array"),
            ("array a) { }", "must return a word")]:
        src.write_text("fn query(" + signature + "\n" + client)
        expect(reason, invoke("check", src, reject=True))
    query = "fn query(array a) returns word { return len(a); }\n"
    for bad, reason in [("query(dst) into result", "unknown stream reader"),
                        ("query(xs) into xs", "not writable stream state")]:
        src.write_text(query + client.replace("query(xs) into result", bad))
        expect(reason, invoke("check", src, reject=True))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lorenz", type=Path, default=ROOT / ".lake/build/bin/lorenz")
    source.CLI = plugin_readers.CLI = parser.parse_args().lorenz.resolve()
    with TemporaryDirectory() as folder:
        ranges(Path(folder))
        scopes(Path(folder))
        signatures(Path(folder))
    print(f"Checked read-only stream queries (Node={bool(NODE)}, WABT={bool(WABT)})")
