"""Check repeat schedules derived from immutable reader lengths."""
from pathlib import Path
from tempfile import TemporaryDirectory

from plugin_chain import compare
from plugin_meter import MASK
from plugin_readers import compile_checked, request_ops
from plugin_repeat import check
from plugins import NODE, engine, expect, invoke


DIRECT = """stream single(mut array dst, array batch) returns word steps infer {
  repeat len(batch) / 3 { emit dst 7; }
  return 1;
}
plugin single upto 512 publish with quota(Calls);
"""

NESTED = """stream nest(mut array dst, array batch, word request) returns word steps infer {
  let k = request;
  repeat min(k, len(batch) / 2) {
    set k = 0;
    repeat len(batch) / 3 {
      emit dst k;
      set k = k + 1;
      if k == 2 { break; }
    }
    emit dst 9;
    if request == 3 { break; }
  }
  return 1;
}
plugin nest upto 16 publish with quota(Calls);
"""

MULTI = """stream multi(mut array dst, array first, array batch) returns word budget infer {
  for x in first {
    repeat min(len(batch) / 3, x) {
      emit dst 7;
      if x == 2 { break; }
    }
    emit dst x;
  }
  return 1;
}
plugin multi upto 64 publish with quota(Calls);
"""


def direct(tmp):
    for d in (1, 3, 7, (1 << 30)+1, 1 << 31, MASK):
        src = tmp / f"stride{d}.lor"
        src.write_text(DIRECT.replace("/ 3", f"/ {d}"))
        expect(f"rows(n,{d})", invoke("check", src))
        check(tmp, src, 512, lambda n: (3*(n//d) + 7, n + n//d),
              lambda xs: [7]*(len(xs)//d),
              ((list(range(n)), []) for n in (0, 2, 3, 6, 7, 15)))
    # A legacy published cap can be smaller than rows(n,3) at natural
    # lengths above 2^32. Retain a checked word countdown in that case.
    legacy = tmp / "word-cap.lorlib"
    formula = "2*min(n,1431655765)+2*min(n,1431655764)+9 width min(n,1431655765)"
    legacy.write_text("export single;\n" + DIRECT.split("plugin ")[0].replace(
        "steps infer", "budget steps " + formula))
    expect("width=min(n,1431655765)", invoke("check", legacy))
    legacy.write_text(legacy.read_text().replace("+9 width", "+1 width"))
    expect("pass step estimate", invoke("check", legacy, reject=True))

    # A zero divisor keeps the ordinary scalar semantics. A smaller
    # literal cap and an unconditional break retain their tighter prices.
    for i, (text, old) in enumerate((
        (DIRECT.replace("/ 3", "/ 0"), "steps<=11 cells<=n"),
        (DIRECT.replace("len(batch) / 3", "min(len(batch) / 3,8)"),
         "steps<=2*min(n,8) + 2*min(n,7) + 15 cells<=n + min(n,8)"),
        (DIRECT.replace("7;", "7; break;"),
         "steps<=3*min(n,1) + 2*min(n,0) + 13 cells<=n + min(n,1)"),
    )):
        src = tmp / f"kept{i}.lor"
        src.write_text(text)
        expect(old, invoke("compile", src, src.with_suffix(".wasm")))


def nested(tmp):
    src = tmp / "nested.lor"
    src.write_text(NESTED)

    def reference(xs, request):
        copies = min(1 if request == 3 else request, len(xs)//2)
        return (list(range(min(2, len(xs)//3))) + [9])*copies

    cases = ((list(range(n)), [k]) for n in (0, 1, 2, 5, 6, 15) for k in (0, 1, 3, MASK))
    check(tmp, src, 16, lambda n: (9*(n//3 + 1)*(n//2) + 15, n + (n//3 + 1)*(n//2)),
          reference, cases)
    wasm = src.with_suffix(".wasm")
    assert request_ops(src, wasm, [6]) == request_ops(src, wasm, [7]) < request_ops(src, wasm, [8])


def readers(tmp):
    src = tmp / "multiple.lor"
    src.write_text(MULTI)
    wasm = src.with_suffix(".wasm")
    meter, bill = compile_checked(src, wasm, 2, limit=64)
    rows, replies = [], []
    for first in ([], [0, 2, 1, MASK]):
        for n in (0, 2, 3, 8, 15):
            m, r = len(first), n//3
            price = (7 + (10 + 6*r)*m, m + n + (1+r)*m, None)
            out = []
            for x in first:
                out.extend([7]*min(r, 1 if x == 2 else x))
                out.append(x)
            for _, loads in compare(src, wasm, (), meter, bill, rows, replies,
                                    [first, list(range(n))], [], price, out):
                assert len(loads) == m
    if NODE:
        assert engine(wasm, rows) == replies
    print(f"Checked {len(rows)} grants for a nested repeat over a different reader")


def providers(tmp):
    old, new = tmp / "old.lorlib", tmp / "new.lorlib"
    src = tmp / "client.lor"
    declaration, plugin = DIRECT.split("plugin ")
    src.write_text('use "old.lorlib";\nplugin ' + plugin)
    old.write_text("export single;\n" + declaration.replace(
        "repeat len(batch) / 3 { emit dst 7; }", """let phase = 0;
  for x in batch {
    set phase = phase + 1;
    if phase == 3 { emit dst 7; set phase = 0; }
  }"""))
    new.write_text("export single;\n" + declaration.replace("batch", "input"))
    for key, flags, steps, cells in (("old", (), 69, 12), ("new", ("--replace", old, new), 13, 8)):
        wasm = tmp / f"{key}.wasm"
        text = invoke("compile", src, wasm, *flags)
        assert text == invoke("certify", src, wasm, *flags)
        expect(f"steps<={steps} cells<={cells}", invoke("price", src, 6, *flags))
        expect("status=4 sent=[7,7]", invoke("trace", src, "--wasm", wasm, *flags,
                                          "1,2,3,4,5,6", steps, cells, 1, 1))
    new.write_text(new.read_text().replace("steps infer", "budget steps 3*rows(n,3)+2 width rows(n,3)"))
    expect("pass step estimate", invoke("check", new, reject=True))


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        tmp = Path(folder)
        direct(tmp)
        nested(tmp)
        readers(tmp)
        providers(tmp)
