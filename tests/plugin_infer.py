"""Check opt-in reader prices against explicit contracts and scalar inference."""
import argparse
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import source
from plugin_meter import MASK
from plugin_readers import wire
from plugins import EX, NODE, ROOT, engine, expect, invoke, report

SAME = "identical admission gates and offers"
PAGE = ("--pages", 1, "--ops", 500000)


def price(client, lengths, steps, cells, *extra):
    expect(f"steps<={steps} cells<={cells} frames<=1", invoke("price", client, *lengths, *extra))


def checked(tmp, name, client, manual, lengths, steps, scalar):
    # Only the price declaration changes. Keep the explicit contract as
    # an independent control for all reader lengths, including zero.
    old, new, legacy = [tmp / f"{name}-{v}.lorlib" for v in ("old", "new", "scalar")]
    old.write_text(manual)
    inferred = re.sub(r"budget steps [^{]+\{", "budget infer {", manual)
    assert inferred != manual
    new.write_text(inferred)
    legacy.write_text(inferred.replace("budget infer", "steps infer"))
    src = tmp / f"{name}.lor"
    src.write_text(f'use "{new.name}";\n{client}')
    expect(SAME, invoke("relink", src, new, old, "--same"))
    wasm = src.with_suffix(".wasm")
    compiled = invoke("compile", src, wasm, *PAGE)
    assert compiled == invoke("certify", src, wasm, *PAGE)
    assert report(compiled)["pages"] == 1
    price(src, lengths, steps, 16384)
    base = tmp / f"{name}-scalar.lor"
    base.write_text(f'use "{legacy.name}";\n{client}')
    price(base, lengths, *scalar)
    assert report(invoke("target", base))["pages"] == 2
    expect("cannot prove identical admission", invoke("relink", base, legacy, new,
                                                      "--same", reject=True))
    return src, wasm, new, base, legacy


def publish(src, wasm, inputs, steps, sent):
    args = [steps, 16384, 1, 1]
    text = invoke("trace", src, "--wasm", wasm, *wire(inputs), *args)
    expect("status=4 sent=[" + ",".join(map(str, sent)) + "] spent=1 remaining=0", text)
    short = [steps-1, *args[1:]]
    expect("status=0", invoke("trace", src, "--wasm", wasm, *wire(inputs), *short))
    if NODE:
        over = [*inputs[:-1], inputs[-1] + [0]]
        denied = dict(status=0, sent=None, spent=0, remaining=1)
        rows = [(inputs, args, True), (inputs, short, True), (over, [MASK, MASK, 1, 1], True)]
        assert engine(wasm, rows) == [dict(status=4, sent=sent, spent=1, remaining=0),
                                      denied, denied]


def gather(tmp):
    # A leading constant would hold an extra stack slot during the product.
    invoke("target", EX / "gather.lor", "--stack", 3)
    code = (ROOT / "lib/gather.lorlib").read_text()
    manual = code.replace("steps infer", "budget steps 8*len(indexes) + 5 width len(indexes)")
    client = "plugin gather upto (16128,128) accept result == 0 publish with quota(Calls);"
    src, wasm, new, base, legacy = checked(tmp, "pick", client, manual, [16128, 128],
                                          1037, (129037, 32384))
    table = list(range(16128))
    indexes = [16127, 0, 5, 5] + list(range(124))
    publish(src, wasm, [table, indexes], 1037, [table[i] for i in indexes])
    price(src, [16128, 0], 13, 16128)
    other = tmp / "aliases.lorlib"
    other.write_text(new.read_text().replace("indexes", "keys").replace("table", "values"))
    expect("identical admission gates", invoke("relink", src, new, other))
    price(src, [17, 1], 21, 19, "--replace", new, other)

    # A client can retain the original denial across an inferred replacement.
    base.write_text(base.read_text().replace("accept result", "budget steps 8*n + 5 width n accept result"))
    expect(SAME, invoke("relink", base, legacy, new, "--same"))
    args = ["8,9", "--reader", "1", 21, 4, 1, 1]
    expect("status=4 sent=[9]", invoke("run", src, *args))
    expect("status=0", invoke("run", base, *args, "--replace", legacy, new, "--same"))


def ranges(tmp):
    (tmp / "search.lorlib").write_bytes((ROOT / "lib/search.lorlib").read_bytes())
    manual = (EX / "ranges.lorlib").read_text().replace("../../lib/search.lorlib", "search.lorlib")
    client = "plugin countInRanges upto (16000,128,128) publish with quota(Calls);"
    src, wasm, *_ = checked(tmp, "windows", client, manual, [16000, 128, 128],
                            178960, (2528016, 32256))
    times = list(range(16000))
    lows, highs = [0, 7, 4] + list(range(125)), [MASK, 7, 3] + list(range(3, 128))
    publish(src, wasm, [times, lows, highs], 178960, [16000, 1, 0] + [4]*125)
    price(src, [0, 0, 0], 16, 0)
    price(src, [0, 3, 2], 88, 7)
    price(src, [64, 1, 0], 656, 65)


def exits(tmp):
    # A scan over the table writes only on the visit that exits it.
    # q is affordable even when the common bound is zero, since q <= n².
    scan = (ROOT / "experiments/review/lookup/scan.lor").read_text()
    src = tmp / "scan.lor"
    src.write_text(re.sub(r"budget steps [^{]+\{", "budget infer {", scan))
    expect("width proof by break", invoke("price", src, "gatherValid", 4096))
    assert report(invoke("target", src))["pages"] == 1
    for t, q in [(0, 0), (0, 9), (2, 5), (4096, 4096)]:
        price(src, [t, q], 14*t*q + 9*q + 11, t + 2*q)
    expect("status=4 sent=[42,35,42]",
           invoke("run", src, "35,17,42,3", "--reader", "2,0,2", 206, 10, 1, 1))

    # Without the outer scan the exit bound is a constant one.
    # The comparison must reject it at n=0, regardless of asymptotic growth.
    src.write_text("""stream first(mut array d, array a, array b) budget infer {
  for x in a { emit d x; break; }
}
plugin first upto 1024 accept 1 publish with quota(Calls);
""")
    price(src, [0, 0], 7, 0)
    price(src, [0, 2], 7, 2)


def fallbacks(tmp):
    src = tmp / "choose.lor"
    head = "stream choose(mut array d, array a, array b, word side) budget infer"
    end = "plugin choose upto 5461 accept 1 publish with quota(Calls);"
    left, right = "for x in a { emit d x; }", "for y in b { emit d y; }"
    skip_a, skip_b = "for x in a { let t = x; }", "for y in b { let t = y; }"
    # Joining unlike branch terms adds both reader lengths. Keep scalar
    # work, scalar width or both exactly where this would raise the price.
    for yes, no, work, cells, equal in [(left, right, 33, 17, 16392),
                                        (left, skip_b, 33, 10, 16392),
                                        (left + skip_b, skip_a + right, 37, 17, 32776)]:
        src.write_text(f"{head} {{ if side {{ {yes} }} else {{ {no} }} }}\n{end}")
        price(src, [1, 8], work, cells)
        price(src, [5461, 5461], equal, 16383)
        invoke("target", src, "--pages", 1)
    src.write_text(head + " { let n = min(side,len(a)); repeat min(n,7) { emit d side; } }\n" + end)
    for n, work in [(0, 17), (1, 21), (8, 43)]:
        price(src, [n, 0], work, n + min(n, 7))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lorenz", type=Path, default=ROOT / ".lake/build/bin/lorenz")
    source.CLI = parser.parse_args().lorenz.resolve()
    with TemporaryDirectory() as folder:
        gather(Path(folder))
        ranges(Path(folder))
        exits(Path(folder))
        fallbacks(Path(folder))
    print(f"Checked inferred reader prices, scalar fallbacks and pinned clients (Node={bool(NODE)})")
