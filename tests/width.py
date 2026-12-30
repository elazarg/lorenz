"""Exercise input-dependent procedure growth, price composition and replacement."""
from pathlib import Path
from tempfile import TemporaryDirectory

from source import ROOT, expect, invoke, quote

LIB = ROOT / "lib/append.lorlib"
CLIENT = ROOT / "examples/append.lor"
MASK = (1 << 32) - 1
BATCH = """export append, pair, repeatPair, choose;
stream copy(mut array dst, array src) steps infer {
  for x in src { emit dst x; }
}
proc append(array dst, array src) {
  call copy(dst, src) {} else {}
}
proc pair(array dst, array src) {
  call append(dst, src);
  call append(src, dst);
}
proc repeatPair(array dst, array src) {
  repeat 2 { call append(dst, src); }
}
proc choose(array dst, array src, word flag) {
  if flag { call pair(dst, src); } else { call append(dst, src); }
}
"""


def append():
    quote(CLIENT, 35, 11, 2)
    expect("published=[[17,7,42]]", invoke("verify", CLIENT, 35, 8, 2, "--published", "17,7,42"))
    short = invoke("trace", CLIENT, 26, 7, 2)
    expect("reserve 2 -> refused (short by 1)", short)
    expect("publish length=2 capacity=2 words=[7,42]", short)
    expect("steps<=70 cells<=20 frames<=2", invoke("portable", CLIENT, 70, 20, 2))
    for budget in ((69, 20, 2), (70, 19, 2), (70, 20, 1)):
        expect("portable estimate exceeds", invoke("portable", CLIENT, *budget, reject=True))

    for size in (0, 1, 3, 4096, 4097, MASK, MASK+1, 10**10):
        width = min(size, MASK)
        steps = size + 6*(size+width) + 6 + 3*width
        cells = 2*size + 3*width
        public = invoke("price", LIB, "appendAll", size).splitlines()[0]
        expect(f"steps<={steps} cells<={cells} frames<=2", public)
        growth = invoke("growth", LIB, "appendAll", "--at", size)
        expect(f"growth=Theta(s) s={size} value={steps}", growth)
        expect(f"public cells<=2*s+0+3*w growth=Theta(s) s={size} value={cells}", growth)


def nested(folder):
    lib = folder / "pair.lorlib"
    lib.write_text(BATCH)
    # Two successive doublings need 3*s extra words. Their two individual
    # caps remain valid when the slope is saturated by a large request.
    for size in (0, 3, 4097, MASK):
        extra = min(3*size, 2*MASK)
        n = size + extra
        for name, work, depth in (("pair", 12*n+13, 3), ("repeatPair", 12*n+15, 3),
                                  ("choose", 12*n+16, 4)):
            public = invoke("price", lib, name, size).splitlines()[0]
            expect(f"steps<={size+work+3*extra} cells<={2*size+3*extra} frames<={depth}", public)
    nonlinear = folder / "square.lorlib"
    nonlinear.write_text("""stream square(mut array dst, array src) steps infer {
  for x in src { for y in src { emit dst x+y; } }
}
proc big(array dst, array src) { call square(dst,src) {} else {} }
""")
    expect("explicit 'upto'", invoke("check", nonlinear, reject=True))
    nonlinear.write_text(nonlinear.read_text().replace("src) {} else", "src) upto 128 {} else"))
    invoke("check", nonlinear)


def declarations(folder):
    exact = ("budget steps s + 3*w + 6*n + 6 cells 2*s + 3*w + 0 frames 2 "
             f"growth w + 0 where w = min({MASK},s)")

    def declare(name, budget):
        file = folder / (name + ".lorlib")
        file.write_text(LIB.read_text().replace("    ensures src", f"    {budget}\n    ensures src", 1))
        return file

    same = declare("exact", exact)
    short = declare("short", exact.replace("growth w + 0", "growth w"))
    for provider in (same, short):
        assert invoke("interface", provider) == invoke("interface", LIB)
        invoke("relink", CLIENT, LIB, provider)

    loose = declare("loose", exact.replace("w + 0 where", "w + 1 where").replace(",s)", ",2*s + 3)"))
    # At s = 3 the declared width is 9 and the fixed growth is 1, so n = 13.
    public, linked = invoke("price", loose, "appendAll", 3).splitlines()
    expect("steps<=114 cells<=33 frames<=2", public)
    expect("steps<=30 cells<=12 frames<=2", linked)
    invoke("check", same, "--against", loose)
    expect("cannot prove procedure signature and bounds",
           invoke("relink", CLIENT, LIB, loose, reject=True))
    client = folder / "loose.lor"
    client.write_text(CLIENT.read_text().replace("../lib/append.lorlib", loose.name))
    invoke("relink", client, loose, same)

    # Both the line and the cap matter, even if only large inputs expose the difference.
    for old, new in ((str(MASK), str(MASK - 1)), (",s)", ",0*s)"), ("6*n + 6", "6*n + 5"),
                     ("frames 2", "frames 1")):
        bad = declare("small", exact.replace(old, new))
        expect("cannot prove budget for 'appendAll'", invoke("check", bad, reject=True))

    for old, new, message in (
        ("s + 3*w + 6*n", "s + 6*n", "both steps and cells"),
        ("2*s + 3*w", "2*s", "both steps and cells"),
        ("3*w + ", "", "growth w"),
        ("growth w + 0", "growth 0", "growth w"),
        ("where w", "where u", "expected 'w'"),
        (",s)", ",2*n)", "expected 's'"),
        (",s)", ",s + -1)", "nonnegative amount"),
        (f"where w = min({MASK},s)", "", "expected 'where'"),
    ):
        bad = declare("malformed", exact.replace(old, new))
        expect(message, invoke("check", bad, reject=True))

    # A push before the copy raises the size available to its affine bound.
    mixed = folder / "mixed.lorlib"
    promise = ("budget steps s + 3*w + 6*n + 11 cells 2*s + 3*w + 3 frames 2 "
               f"growth w + 1 where w = min({MASK},s + 1)")
    code = BATCH.replace("proc append(array dst, array src) {",
                         "proc append(array dst, array src) BILL { push dst 5;")
    mixed.write_text(code.replace("BILL", promise))
    expect("steps<=74 cells<=21 frames<=2", invoke("price", mixed, "append", 3))
    for old, new in (("s + 1)", "s)"), ("w + 1 where", "w where"), ("3 frames", "2 frames")):
        mixed.write_text(code.replace("BILL", promise.replace(old, new)))
        expect("cannot prove budget for 'append'", invoke("check", mixed, reject=True))

    # A literal three still belongs to the ordinary polynomial or fixed cell price.
    legacy = folder / "legacy.lorlib"
    plain = "budget steps s + 3*n + 1 cells 2*s + 3 frames 1 growth 0"
    legacy.write_text(f"proc keep(array x) {plain} {{}}")
    invoke("check", legacy)
    legacy.write_text(f"proc keep(array x) {plain} where w = min(8,s) {{}}")
    expect("width declaration requires", invoke("check", legacy, reject=True))


def replace(folder):
    broad = folder / "broad.lorlib"
    broad.write_text(LIB.read_text().replace("width len(src)", "width 2*len(src)"))
    invoke("check", LIB, "--against", broad)
    expect("cannot prove procedure signature and bounds",
           invoke("relink", CLIENT, LIB, broad, reject=True))
    client = folder / "client.lor"
    client.write_text(CLIENT.read_text().replace("../lib/append.lorlib", broad.name))
    invoke("relink", client, broad, LIB)
    assert invoke("explore", client, 6) == invoke("explore", CLIENT, 6)


if __name__ == "__main__":
    append()
    with TemporaryDirectory() as tmp:
        nested(Path(tmp))
        declarations(Path(tmp))
        replace(Path(tmp))
    print("Checked input-dependent procedure prices, growth, repetition and provider swaps")
