"""Check symbolic ceilings, exact schedules and their numerical prices."""
from pathlib import Path
from tempfile import TemporaryDirectory

from source import ROOT, expect, invoke


SOURCE = """fn bump(word x) returns word budget steps 11 { return x + 1; }
fn idle(array a) steps infer {}
fn locate(array a, array table, word key) returns word budget steps 4*bits(n) + n + 8 {
  let pos = 0;
  partition x in table while x < key into pos;
  return pos;
}
fn nested(array dst, array first, array second) steps infer {
  call locate(dst, second, 1);
}
fn scan(array dst, array table) steps infer {
  repeat len(dst) {
    let pos = 0;
    partition x in table while x < 1 into pos;
  }
}
stream copy(mut array dst, array src) budget steps 3*n + 1 + n*n width n + 3 {
  for item in src { emit dst item; }
}
stream silent(mut array dst) steps infer {}
stream choose(mut array dst, array a, array b, word side)
    budget steps 6*n + bits(n) + 5 width n {
  if side { for x in a { emit dst x; } }
  else { for y in b { emit dst y; } }
}
stream mixed(mut array dst, array a, array b) budget steps 3*len(a) + 1 width n {
  for x in a { emit dst x; }
}
proc own(array a) budget steps s + n*n + 4 cells 2*s + 3 frames 2 growth 2 {}
proc pass(array a) {}
proc layered(array a) budget steps s + n*bits(n)*bits(n) + 2 cells 2*s + 3 frames 1 growth 3 {}
"""


def bounds(path):
    def show(fn, *args):
        return invoke("growth", path, fn, *args)

    empty = show("idle")
    expect("expanded steps<=0 growth=zero", empty)
    assert "value=" not in empty
    word = show("bump", "--at", 0)
    expect("public steps<=11 growth=Theta(1) n=0 value=11", word)
    expect("expanded steps<=4 growth=Theta(1) n=0 value=4", word)

    direct = show("locate", "--at", 0)
    expect("public steps<=4*bits(n)+n+8 growth=Theta(n) n=0 value=8", direct)
    expect("expanded steps<=4*bits(n)+6 growth=Theta(bits(n)) n=0 value=6", direct)
    expect("exact when each array has its indicated length", direct)

    # The inline call examines the second reader. Its fixed length may
    # exceed n. The public quote must cover the whole input.
    nested = show("nested", "--fixed", "first", 1, "--at", 4, "--fixed", "second", 16)
    expect("public n bounds every array, including fixed lengths", nested)
    expect("public steps<=4*bits(n)+n+10 growth=Theta(n) n=16 value=46", nested)
    expect("expanded steps<=4*5+8 growth=Theta(1) n=4 value=28", nested)
    expect("exact when each array", nested)
    expect("n=16 steps=46", invoke("price", path, "nested", 16))

    for pins, growth, steps in [
            ([], "n*bits(n)", 69),
            (["--fixed", "table", 2], "n", 53),
            (["--fixed", "dst", 3], "bits(n)", 52),
            (["--fixed", "dst", 0], "1", 1),
            (["--fixed", "dst", 3, "--fixed", "table", 8], "1", 64)]:
        report = show("scan", "--at", 4, *pins)
        row = next(s for s in report.splitlines() if s.startswith("expanded steps<="))
        expect(f"growth=Theta({growth}) n=4 value={steps}", row)
        expect("no execution lower bound", report)
        assert "exact" not in report

    stream = show("copy", "--at", 4)
    expect("public pass_steps<=3*n+1+n*n growth=Theta(n^2) n=4 value=29", stream)
    expect("expanded pass_steps<=3*n+1 growth=Theta(n) n=4 value=13", stream)
    expect("public width<=n+3 growth=Theta(n) n=4 value=7", stream)
    expect("expanded width<=n growth=Theta(n) n=4 value=4", stream)
    expect("expanded width<=0 growth=zero", show("silent"))
    expect("pass_steps=29 width=7", invoke("price", path, "copy", 4))

    proc = show("own", "--at", 4)
    expect("q(n)=n*n+4", proc)
    expect("public steps<=s+q(s+2) growth=Theta(s^2) s=4 value=44", proc)
    expect("public cells<=2*s+3 growth=Theta(s) s=4 value=11", proc)
    expect("public frames<=2 growth=Theta(1) s=4 value=2", proc)
    expect("steps<=44 cells<=11 frames<=2", invoke("price", path, "own", 4))
    expect("steps<=s+q(s+0) growth=Theta(s) s=4 value=5", show("pass", "--at", 4))
    expect("steps<=s+q(s+3) growth=Theta(s*bits(s)^2) s=4 value=69", show("layered", "--at", 4))


def streams(path):
    examples = ROOT / "examples/plugins"
    gather = examples / "gather.lor"
    table = invoke("growth", gather, "gatherValid", "--fixed", "table", 4096, "--at", 4)
    keys = invoke("growth", gather, "gatherValid", "--fixed", "indexes", 4, "--at", 4096)
    empty = invoke("growth", gather, "gatherValid", "--fixed", "indexes", 0, "--at", 4096)
    expect("n bounds unfixed reader lengths, fixed=[table=4096]", table)
    for label in ["public", "expanded"]:
        expect(f"{label} pass_steps<=6*n+7 growth=Theta(n) n=4 value=31", table)
        expect(f"{label} width<=n growth=Theta(n) n=4 value=4", table)
        expect(f"{label} pass_steps<=31 growth=Theta(1) n=4096 value=31", keys)
        expect(f"{label} width<=4 growth=Theta(1) n=4096 value=4", keys)
        expect(f"{label} pass_steps<=7 growth=Theta(1) n=4096 value=7", empty)
        expect(f"{label} width<=0 growth=zero n=4096 value=0", empty)

    # The batch is the outer scan. Pinning it leaves only a linear policy scan.
    payout = examples / "payout.lor"
    batch = invoke("growth", payout, "payout", "--fixed", "batch", 4, "--at", 10)
    expect("public pass_steps<=40*n+511 growth=Theta(n) n=10 value=911", batch)
    expect("expanded pass_steps<=(10*n+121)*4+27 growth=Theta(n) n=10 value=911", batch)
    expect("public width<=4 growth=Theta(1) n=10 value=4", batch)
    policy = invoke("growth", payout, "payout", "--fixed", "policy", 10, "--at", 4)
    expect("public pass_steps<=21*n*n+137*n+27 growth=Theta(n^2) n=4 value=911", policy)
    both = invoke("growth", payout, "payout", "--fixed", "batch", 4, "--fixed", "policy", 10)
    expect("public pass_steps<=911 growth=Theta(1)", both)
    expect("expanded pass_steps<=911 growth=Theta(1)", both)
    zero = invoke("growth", payout, "payout", "--fixed", "batch", 0, "--at", 100)
    for label in ["public", "expanded"]:
        expect(f"{label} pass_steps<=27 growth=Theta(1) n=100 value=27", zero)
        expect(f"{label} width<=0 growth=zero n=100 value=0", zero)

    # Common prices use the longest input. The two branches are alternatives.
    choose = invoke("growth", path, "choose", "--fixed", "a", 8, "--at", 2)
    expect("public pass_steps<=6*max(n,8)+max(bits(n),4)+5 growth=Theta(n) n=2 value=57", choose)
    expect("expanded width<=max(8,n) growth=Theta(n) n=2 value=8", choose)
    fixed = invoke("growth", path, "choose", "--fixed", "a", 8, "--at", 20, "--fixed", "b", 3)
    expect("fixed=[a=8,b=3]", fixed)
    expect("public pass_steps<=57 growth=Theta(1) n=20 value=57", fixed)
    expect("expanded width<=8 growth=Theta(1) n=20 value=8", fixed)
    mixed = invoke("growth", path, "mixed", "--fixed", "a", 8, "--at", 20)
    expect("public pass_steps<=25 growth=Theta(1) n=20 value=25", mixed)
    expect("public width<=max(n,8) growth=Theta(n) n=20 value=20", mixed)
    expect("expanded width<=8 growth=Theta(1) n=20 value=8", mixed)

    merge = invoke("growth", ROOT / "lib/merge.lorlib", "mergeSorted", "--fixed", "b", 8, "--at", 2)
    expect("public width<=2*max(n,8) growth=Theta(n) n=2 value=16", merge)
    expect("expanded width<=n+8 growth=Theta(n) n=2 value=10", merge)

    unpack = invoke("growth", examples / "unpack.lor", "unpack", "--fixed", "pairs", 10, "--at", 1)
    expect("public width<=40 growth=Theta(1) n=1 value=40", unpack)
    expect("expanded width<=80 growth=Theta(1) n=1 value=80", unpack)
    expect("proved width<=40 growth=Theta(1) n=1 value=40", unpack)


def refusals(path):
    for args in [
            (), ("missing",), ("idle", "--fixed", "a"), ("idle", "--at"),
            ("bump", "--fixed", "x", 1), ("copy", "--fixed", "dst", 1),
            ("copy", "--fixed", "src", 1, "--fixed", "src", 2),
            ("choose", "--fixed", "unknown", 1), ("choose", "--fixed", "side", 1),
            ("own", "--fixed", "a", 1), ("locate", "--fixed", "key", 4),
            ("locate", "--fixed", "a", 1, "--fixed", "a", 2),
            ("scan", "--at", 1, "--at", 2), ("scan", "--at", -1),
            ("scan", "--fixed", "dst", "x"), ("idle", "--at", "9" * 21),
            ("idle", "--foo", 0)]:
        invoke("growth", path, *args, reject=True)

    # A small valid declaration can request a huge decimal result.
    chunk = "(" + "*".join(["9" * 20] * 40) + ")"
    for copies, reason in [(8, "value"), (16, "formula")]:
        formula = "*".join([chunk] * copies)
        path.write_text("fn big(array a) budget steps " + formula + " {}")
        expect(f"growth {reason} too large", invoke("growth", path, "big", "--at", 0, reject=True))

    # A common formula must fit the work limit before constant folding.
    path.write_text("stream big(mut array d, array a) budget steps " + formula + " width 0 {}")
    expect("growth formula too large", invoke("growth", path, "big", "--fixed", "a", 2, reject=True))


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        src = Path(tmp) / "growth.lorlib"
        src.write_text(SOURCE)
        bounds(src)
        streams(src)
        refusals(src)
    print("growth reports passed")
