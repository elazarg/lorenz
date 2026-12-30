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
from plugin_meter import MASK, Module
from plugin_readers import compile_checked, compare_meter, node, wire
from plugins import EX, NODE, ROOT, WABT, engine, expect, invoke, report

RANGES = EX / "ranges.lor"
SEARCH = ROOT / "lib/search.lorlib"


def counts(times, lows, highs):
    if len(lows) != len(highs) or times != sorted(times):
        return None
    return [max(0, bisect_right(times, b) - bisect_left(times, a)) for a, b in zip(lows, highs)]


def price(readers):
    n, l, h = map(len, readers)
    pairs = min(l, h)
    # Two argument reads, dispatch and the published 8*bits(n)+29,
    # plus two advances and an emission. The sortedness scan costs 10*n.
    return 10*n + pairs*(8*n.bit_length() + 36) + 16, n + l + h + pairs, None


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

    # Each query pays for one timestamp even though the endpoints have length four.
    trace = invoke("trace", RANGES, "--wasm", wasm, "7", "--reader", "7,8,0,1",
                   "--reader", f"7,8,7,{MASK}", 202, 13, 1, 1)
    expect("work=199 cells=13 frames=1", trace)
    expect("steps<=614416 cells<=16384", invoke("price", RANGES, 4096, 4096, 4096))
    expect("steps<=41116 cells<=4099", invoke("price", RANGES, 4096, 1, 1))
    expect("steps<=180250 cells<=12289", invoke("price", RANGES, 1, 4096, 4096))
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
    library = SEARCH.read_text()
    old.write_text(library)
    names = r"\b(sorted_words|key|item|position|lower|upper|left|right|count|expected)\b"
    new.write_text(re.sub(names, r"fresh_\1", library))
    expect("identical admission gates and offers", invoke("relink", src, old, new, "--same"))
    readers = [[2, 3, 4, MASK], [2, 2, 3, 5, 5, MASK]]
    sent = [3, 0, 2, 1, 1, 3, 2, 0, 4, 0, 0, MASK, 13, 14, 1]
    args = [MASK, MASK, 1, 1, 1]
    for extra in ((), ("--replace", old, new, "--same")):
        wasm = tmp / ("renamed.wasm" if extra else "probe.wasm")
        meter, bill = compile_checked(src, wasm, 2, extra, limit=8)
        text = invoke("trace", src, "--wasm", wasm, *wire(readers), *args, *extra)
        expect("status=4 sent=" + json.dumps(sent, separators=(",", ":")), text)
        compare_meter(meter, bill, readers, args, True, 4, sent, text)
        if NODE:
            assert node(wasm, *wire(readers), *args, "--certify", src, *extra)["sent"] == sent

    # Equal prices alone cannot certify a changed predicate, argument or destination.
    for before, after in (("item < key", "item <= key"),
                          ("bisect_right(sorted_words, upper)", "bisect_right(sorted_words, lower)"),
                          ("into right;", "into left;")):
        new.write_text(library.replace(before, after))
        expect("identical admission gates", invoke("relink", src, old, new))
        expect("cannot prove matching", invoke("relink", src, old, new, "--same", reject=True))


def named_prices(tmp):
    stream = RANGES.with_suffix(".lorlib").read_text().replace("../../lib/search.lorlib", "search.lorlib")
    text = RANGES.read_text().replace('use "ranges.lorlib";', stream)
    (tmp / "search.lorlib").write_text(SEARCH.read_text())
    src = tmp / "priced.lor"
    for term in ("bits(len(lows))", "bits(len(highs))", "bits(len(missing))", "bits(n)"):
        src.write_text(text.replace("bits(len(times))", term))
        error = invoke("check", src, reject=True)
        if term in ("bits(len(lows))", "bits(len(highs))"):
            expect("pass step estimate", error)
        elif "missing" in term:
            expect("expected a reader", error)
        else:
            expect("use either reader lengths", error)
    src.write_text(text.replace("8*bits", "7*bits"))
    expect("pass step estimate", invoke("check", src, reject=True))

    # Price and run a search on the second and third ABI reader slots.
    times, lows, highs = [0, 0, 8, 10, 11, 12, 13, 14], [0, 7], [9, 8]
    for order in ((1, 0, 2), (1, 2, 0)):
        names = ["times", "lows", "highs"]
        signature = ", ".join("array " + names[i] for i in order)
        src.write_text(text.replace("array times, array lows, array highs", signature))
        readers = [[times, lows, highs][i] for i in order]
        wasm = tmp / f"slot{order.index(0)}.wasm"
        meter, bill = compile_checked(src, wasm, 3, limit=4096)
        rows, replies = [], []
        list(compare(src, wasm, (), meter, bill, rows, replies, readers, [],
                     price([times, lows, highs]), [3, 1]))
        if NODE:
            assert engine(wasm, rows) == replies

    growth = ("growth", RANGES, "countInRanges")
    expect("growth=Theta(n*bits(n)) n=4096 value=614412", invoke(*growth, "--at", 4096))
    expect("public pass_steps<=140*n+40972 growth=Theta(n) n=1 value=41112",
           invoke(*growth, "--fixed", "times", 4096, "--at", 1))
    expect("public pass_steps<=10*n+8*bits(n)+48 growth=Theta(n) n=4096 value=41112",
           invoke(*growth, "--fixed", "lows", 1, "--fixed", "highs", 1, "--at", 4096))


def search_depth(tmp):
    for src, full, chosen, depth in ((RANGES, 10645632, 4575360, 13),
                                     (EX / "ranges-compact.lor", 650252, 470540, 14)):
        old = tmp / f"{src.stem}-reference.wasm"
        new = tmp / f"{src.stem}-narrow.wasm"
        ref = invoke("compile", src, old, "--baseline")
        assert ref == invoke("certify", src, old)
        assert report(ref)["ops"] == full
        args = ("--ops", chosen)
        best = invoke("compile", src, new, *args)
        assert best == invoke("certify", src, new, *args) == invoke("target", src, *args)
        assert report(best)["ops"] == chosen
        invoke("certify", src, old, *args, reject=True)
        invoke("target", src, "--ops", chosen - 1, reject=True)
        changes = [(a, b) for a, b in zip(old.read_bytes(), new.read_bytes(), strict=True) if a != b]
        assert changes == [(32, depth), (32, depth)]
        for binary in (old, new):
            expect("sent=[2,0]", invoke("trace", src, "--wasm", binary,
                                        "1,1,2", "--reader", "1,2", "--reader", "1,1", MASK, MASK, 1, 1))

    # The table is in the middle slot and the endpoint capacities are much
    # larger. A query at the first key needs every round at a power of two.
    (tmp / "search.lorlib").write_text(SEARCH.read_text())
    body = RANGES.with_suffix(".lorlib").read_text().replace("../../lib/search.lorlib", "search.lorlib")
    body = body.replace("array times, array lows", "array lows, array times")
    src = tmp / "depth.lor"
    for cap in (0, 1, 2, 3, 4, 7, 8, 15, 16, 17):
        src.write_text(body + f"\nplugin countInRanges upto (128,{cap},128) publish with quota(Calls);\n")
        wasm = tmp / f"depth-{cap}.wasm"
        text = invoke("compile", src, wasm, "--ops", 62000)
        assert text == invoke("certify", src, wasm, "--ops", 62000)
        lows, highs = [0, 1, MASK], [0, 1, MASK]
        times = list(range(cap))
        readers = [lows, times, highs]
        out = counts(times, lows, highs)
        grant = [*price([times, lows, highs])[:2], 1, 1]
        trace = invoke("trace", src, "--wasm", wasm, *wire(readers), *grant)
        expect("sent=" + json.dumps(out, separators=(",", ":")), trace)
        if WABT:
            compare_meter(Module(wasm.read_bytes()), report(text), readers, grant, True, 4, out, trace)
        if NODE:
            assert engine(wasm, [(readers, grant, True)]) == [
                dict(status=4, sent=out, spent=1, remaining=0)]


def routed_search(tmp):
    (tmp / "search.lorlib").write_text(SEARCH.read_text())
    stream = RANGES.with_suffix(".lorlib").read_text().replace("../../lib/search.lorlib", "search.lorlib")
    (tmp / "ranges.lorlib").write_text(stream)
    src = tmp / "two.lor"
    src.write_text("""use "ranges.lorlib";
stream copy(mut array dst, array input) returns word steps infer {
  for x in input { emit dst x; }
  return 1;
}
plugin countInRanges upto 64 then copy publish with quota(Calls);
""")
    wasm = tmp / "two.wasm"
    text = invoke("compile", src, wasm, "--ops", 44000)
    expect("ops=43189 ", text)
    assert text == invoke("certify", src, wasm)
    # The previous optimized wrapper shared gate expressions and used
    # 32 rounds. The reference wrapper alone cannot replay that layout.
    old = tmp / "two-wide.wasm"
    data = bytearray(wasm.read_bytes())
    for site in (929, 1042):
        assert data[site] == 7
        data[site] = 32
    old.write_bytes(data)
    expect("ops=167989 ", invoke("certify", src, old))
    for binary in (wasm, old):
        expect("sent=[3,1,0]", invoke("trace", src, "--wasm", binary, "0,1,2,2,2,9",
                                      "--reader", "2,0,5", "--reader", "3,0,4", 5000, 256, 1, 1))
    # Six rounds would miss the worst case at capacity.
    data[929] = data[1042] = 6
    wrong = tmp / "too-short.wasm"
    wrong.write_bytes(data)
    invoke("certify", src, wrong, reject=True)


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
        search_depth(Path(folder))
        routed_search(Path(folder))
        signatures(Path(folder))
        named_prices(Path(folder))
    print(f"Checked read-only stream queries (Node={bool(NODE)}, WABT={bool(WABT)})")
