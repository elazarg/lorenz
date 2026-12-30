"""Exercise record loops, field order, handoff shapes and quotient prices."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import source
from plugin_meter import MASK, Module
from plugin_values import APP, LIB, LIMITS, SAMPLE, compare
from plugins import EX, WABT, expect, invoke, report

ROWS = EX / "allowance-rows.lor"
PROVIDER = ROWS.with_suffix(".lorlib")


def price(n, sinks):
    rows = n // 2
    return [32*rows*rows + 84*rows + 37 + 2*(len(sinks)-1), n + 6*rows, 1]


def payments(folder):
    image = folder / "payments.wasm"
    built = invoke("compile", ROWS, image, "--pages", 1)
    assert invoke("certify", ROWS, image) == built
    expect("intermediate<=768", built)
    expect("lookup limits stride 3 key 0 into 2 upto 256", built)
    bill = report(built)
    meter = Module(image.read_bytes()) if WABT else None
    for n in (0, 1, 2, 5, 6, 7, 8, 511, 512):
        q = json.loads(invoke("certify", ROWS, image, "--quote-json", "--lengths", n))
        steps, cells, frames = price(n, ["publish"])
        assert q["source"] == dict(steps=steps, cells=cells, frames=frames, calls=n//2 + 1)
        assert q["guest"]["ops"] <= bill["ops"]
    for xs, total, table in [
            ([], 0, {}), ([501], 0, LIMITS), (SAMPLE, 4400, LIMITS),
            (SAMPLE, 4401, LIMITS), (SAMPLE[:-1], 3700, LIMITS),
            (SAMPLE, 4400, {501:3500}), (SAMPLE, 4400, {501:3500, 733:1199}),
            (SAMPLE, 4400, {501:3500, 733:"abort"}),
            ([7, 1, 7, 1, 7, 1], 3, {7:3}),
            ([7, 1, 7, 0], 1, {7:1}), ([7, 1, 7, 2], 1, {7:1}),
            ([0, MASK, 1, 1], 0, {0:MASK, 1:1})]:
        steps, cells, frames = price(len(xs), ["publish"])
        grants = [(steps, cells, frames, len(xs)//2 + 1)]
        if xs == SAMPLE and table == LIMITS and total == 4400:
            grants += [(steps-1, cells, 1, 3), (steps, cells-1, 1, 3), (steps, cells, 0, 3)]
            grants += [(steps, cells, 1, calls) for calls in range(4)]
        for grant in grants:
            compare(ROWS, image, meter, xs, table, [*grant, total], tariff=price)
    distinct = list(range(256))
    whole = [x for k in distinct for x in (k, 1)]
    compare(ROWS, image, None, whole, dict.fromkeys(distinct, 1),
            [*price(512, ["publish"]), 257, 256], tariff=price)

    if meter:
        reads, writes = [], []
        receipt = meter.run(SAMPLE[:-1], [5, MASK, MASK, 1, 4, 3700], [True],
                            reads=reads, writes=writes, lookup=LIMITS)
        assert receipt.status == 1 and not reads and not writes

    # A legacy client can count these records in words. Each provider
    # gets the same control word and existing reader, without transposition.
    invoke("check", PROVIDER, "--against", LIB)
    flags = ("--replace", LIB, PROVIDER)
    other = folder / "replacement.wasm"
    invoke("compile", APP, other, *flags)
    assert other.read_bytes() == image.read_bytes()
    compare(APP, other, meter, SAMPLE, LIMITS, [577, 24, 1, 3, 4400], swap=flags, tariff=price)


PAIRS = """stream pack(mut array out {key,value}, array x {a,b}, array y {c,d,e}) returns word
    budget infer {
  emit out {key = 5, value = 1};
  for i at u in x {
    for j at v in y {
      if v == 1 { break; }
      emit out {key = i.a + j.c, value = i.b + j.d + j.e + u};
    }
  }
  return 1;
}
plugin pack upto 32 accept 1 publish with quota(Calls);"""


def paired(folder):
    path = folder / "pairs.lor"
    image = folder / "pairs.wasm"
    tariff = ("budget steps (36*rows(len(y),3) + 20)*rows(len(x),2) + 19 "
              "width 2*rows(len(x),2)*rows(len(y),3) + 2")
    good = PAIRS.replace("budget infer", tariff)
    path.write_text(good)
    text = invoke("compile", path, image)
    assert invoke("certify", path, image) == text
    for left, right, out in [
            ("-", "-", [5, 1]), ("-", "1,2", None), ("1", "-", None),
            ("11,1,22,2", "0,2,3,5,6,7", [5, 1, 11, 6, 22, 8]),
            ("11,1", "0,2,3,4", None), ("11,1,22", "0,2,3", None)]:
        x, y = [len(s.split(",")) if s != "-" else 0 for s in (left, right)]
        q = json.loads(invoke("certify", path, image, "--quote-json", "--lengths", f"{x},{y}"))
        a, b = x//2, y//3
        assert q["source"]["cells"] == x+y+2+2*a*b
        work = q["source"]["steps"]
        assert work == (36*b+20)*a + 19 + 17, (x, y, work)
        trace = invoke("trace", path, "--wasm", image, left, "--reader", right,
                       work, q["source"]["cells"], 1, 1)
        expect("invalid status=1 sent=none spent=0" if out is None else
               "accepted status=4 sent=" + str(out).replace(" ", ""), trace)
    for old, new in [(" + 19 ", " + 18 "), ("width 2*", "width 1*"),
                     ("len(y),3", "len(x),3"), ("len(x),2", "len(x),0"),
                     ("len(y),3", "len(y),4294967296")]:
        path.write_text(good.replace(old, new))
        invoke("check", path, reject=True)


def syntax(folder):
    decl = folder / "syntax.lorlib"
    simple = """export collect;
stream collect(mut array dst {a,b}, array src {id,n}) returns word steps infer {
  for p at k in src { emit dst {a = p.id, b = p.n + k}; }
  return 1;
}
"""
    decl.write_text(simple)
    api = invoke("interface", decl)
    expect("mut array dst {a, b}, array src {id, n}", api)
    expect("width=2*rows(n,2)", api)
    new = folder / "rename.lorlib"
    new.write_text(simple.replace("src", "input").replace("dst", "out"))
    invoke("check", new, "--against", decl)
    for variant in (simple.replace("id,n", "n,id"),
                    simple.replace("a,b", "b,a").replace("a =", "b =").replace(", b =", ", a =")):
        new.write_text(variant)
        expect("record fields", invoke("check", new, "--against", decl, reject=True))
    fields = ",".join(f"f{i}" for i in range(65))
    for old, invalid in [("id,n", "id,id"), ("id,n", ""), ("id,n", fields),
                         ("p.n", "p.x"), ("p.n", "p"), ("p.n", "p.k"),
                         ("at k", "at p"), ("in src", "in reverse src"),
                         ("in src", "in src limit 2"), ("in src", "in src, x in src"),
                         ("emit dst", "set k = 0; emit dst"),
                         ("emit dst", "set p.id = 7; emit dst"),
                         ("emit dst", "if index x = 0 in src {} emit dst"),
                         ("a = p.id", "b = p.id"), ("b = p.n + k", "a = p.n"),
                         ("{a = p.id, b = p.n + k}", "p.id"),
                         ("{a = p.id, b = p.n + k}", "{a = p.id}"),
                         ("emit dst", "finish dst"),
                         ("return 1;", "return p.id;")]:
        new.write_text(simple.replace(old, invalid))
        error = invoke("check", new, reject=True)
        assert "expected declaration" not in error, error

    # Check every link before the first request. An unlabeled legacy
    # handoff keeps its explicit numeric stride.
    main = folder / ROWS.name
    provider = folder / PROVIDER.name
    main.write_text(ROWS.read_text())
    provider.write_text(PROVIDER.read_text().replace("array rows {payee,total,limit}",
                                                     "array rows {total,payee,limit}"))
    expect("record fields", invoke("check", main, reject=True))
    provider.write_text(PROVIDER.read_text())
    for old, invalid in [("key payee", "key absent"), ("into limit", "into missing"),
                         ("key payee into limit", "stride 2 key 0 into 1")]:
        main.write_text(ROWS.read_text().replace(old, invalid))
        invoke("check", main, reject=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lorenz", type=Path, default=source.ROOT / ".lake/build/bin/lorenz")
    source.CLI = parser.parse_args().lorenz.resolve()
    with TemporaryDirectory() as tmp:
        syntax(Path(tmp))
        paired(Path(tmp))
        payments(Path(tmp))
    print("Checked ordered record views, grouped output, entry guards and nested record prices")
