"""Check that one-bit comparisons are interchangeable only as conditions."""
from pathlib import Path
from tempfile import TemporaryDirectory

from plugins import MASK, NODE, engine, expect, invoke, report


def stream(body):
    return f"""export choose;
stream choose(mut array out, array bits) returns word steps infer {{
  for x in bits {{ {body} }}
  return 1;
}}
"""


def branch(expr):
    return stream(f"if {expr} {{ emit out x; }}")


def check(folder):
    app, before, after = (folder / name for name in ("app.lor", "a.lorlib", "b.lorlib"))
    app.write_text('use "a.lorlib";\n'
                   'plugin choose upto 32 budget steps 32*n + 8 width n publish with quota(Calls);\n')

    def compare(a, b, same=True):
        before.write_text(a)
        after.write_text(b)
        args = ("relink", app, before, after)
        if not same:
            invoke(*args)  # A price-only replacement must still pass.
        expect("identical admission gates and offers" if same else "cannot prove matching",
               invoke(*args, "--same", reject=not same))

    for bit in range(32):
        m = hex(1 << bit)
        compare(branch(f"(x & {m}) == {m}"), branch(f"x & {m}"))
    compare(branch("2 == (2 & x)"), branch("2 & x"))
    compare(branch("2 == (2 & x)"), branch("x & 2"))
    compare(branch("0 != (x & 3)"), branch("x & 3"))
    compare(branch("(x & 2) == 2"), branch("(x & 2) != 0"))
    for m in (0, 3, 0x80000001):
        compare(branch(f"(x & {m}) == {m}"), branch(f"x & {m}"), False)
    compare(branch("(x & 2) == 1"), branch("x & 2"), False)
    compare(branch("(x & 2) == 2"), branch("x & 1"), False)
    compare(branch("((x & 2) == 2) + 4294967295"), branch("(x & 2) + 4294967295"), False)
    compare(stream("emit out (x & 2) == 2;"), stream("emit out x & 2;"), False)

    if NODE:
        for lib, expected in ((before, [0, 1]), (after, [0, 2])):
            numeric = lib.with_suffix(".wasm")
            extra = () if lib == before else ("--replace", before, after)
            invoke("compile", app, numeric, *extra)
            assert engine(numeric, [([0, 2], [MASK, MASK, 1, 1], True)])[0]["sent"] == expected

    compare(branch("(x & 0x80000000) == 0x80000000"), branch("x & 0x80000000"))
    image, swap = folder / "original.wasm", folder / "replacement.wasm"
    flags = ("--replace", before, after, "--same")
    baseline = folder / "baseline.wasm"
    ref = invoke("compile", app, baseline, "--baseline")
    assert invoke("certify", app, baseline) == ref
    for file, args in ((image, ()), (swap, flags)):
        built = invoke("compile", app, file, *args)
        assert built == invoke("certify", app, file, *args)
        if NODE:
            xs = [0, 1, 0x7fffffff, 0x80000000, MASK]
            assert engine(file, [(xs, [MASK, MASK, 1, 1], True)])[0]["sent"] == xs[-2:]
    assert image.read_bytes() == swap.read_bytes()
    fast = report(invoke("target", app))
    assert fast["bytes"] < report(ref)["bytes"] and fast["ops"] < report(ref)["ops"]
    invoke("target", app, "--ops", fast["ops"], "--baseline", reject=True)
    invoke("target", app, "--ops", fast["ops"])

    # A baseline eager select reproduces the previous predicated image,
    # including its explicit equality. Replay it against the branch source.
    legacy = folder / "legacy.wasm"
    before.write_text(stream("emit out select((x & 2) == 2, 10, 20);"))
    old = invoke("compile", app, legacy, "--baseline")
    before.write_text(stream("if (x & 2) == 2 { emit out 10; } else { emit out 20; }"))
    assert old == invoke("certify", app, legacy)
    new = report(invoke("target", app, "--min", "bytes"))
    assert new["bytes"] < report(old)["bytes"] and new["ops"] < report(old)["ops"]


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        check(Path(tmp))
    print("Checked every one-bit mask, negative replacements and high-bit execution")
