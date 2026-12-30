"""A plugin's client chooses how a stream result authorizes the next effect."""
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

from plugin_chain import compare
from plugin_meter import MASK, Module
from plugins import EX, NODE, ROOT, WABT, engine, expect, invoke, report, wire

FRAME = EX / "gather-frame.lor"
PUBLISH = " publish with quota(Calls);"
COPY = """stream copy(mut array d, array a) steps infer {
  for x in a { emit d x; }
}
"""
PICK = """export pick;
stream pick(mut array d, array table, array indexes) returns word
    budget steps 8*len(indexes) + 5 width len(indexes) {
  let misses = 0;
  for i in indexes {
    if index x = i in table { emit d x; }
    else { set misses = misses + 1; }
  }
  return misses;
}
"""


def gathered(tmp):
    summary = invoke("check", FRAME)
    assert summary == invoke("portable", FRAME) == invoke("interface", FRAME)
    expect("plugin gather then stuffFrame readers=2", summary)
    wasm = tmp / "gather-frame.wasm"
    text = invoke("compile", FRAME, wasm)
    assert text == invoke("certify", FRAME, wasm)
    bill = report(text)
    meter = Module(wasm.read_bytes()) if WABT else None
    rows, replies = [], []

    def check(table, indexes, trace=False):
        n = max(len(table), len(indexes))
        # Two predicates add four and two steps. Neither changes the scratch bound.
        price = (18*n + 26, len(table) + len(indexes) + 3*n + 2, n)
        valid = all(i < len(table) for i in indexes)
        payload = wire([table[i] for i in indexes]) if valid else None
        for r, reads in compare(FRAME, wasm, (), meter, bill, rows, replies,
                                [table, indexes], [], price, payload, trace=trace):
            # A partial selection may reach scratch but never the framing pass.
            if not valid:
                assert all(reader < 2 for reader, _ in reads)
                assert r.stores == sum(i < len(table) for i in indexes)

    for indexes in ([1, 2], [1, 3], []):
        check([10, 0, 7], indexes, trace=True)
    if NODE or meter:
        for k, m in product(range(3), repeat=2):
            for table in product((0, MASK), repeat=k):
                for indexes in product((0, 1, 2, MASK), repeat=m):
                    check(list(table), list(indexes))
    if NODE:
        assert engine(wasm, rows) == replies
    print(f"Checked {len(rows)} gather and frame requests")


def request_bounds(tmp):
    # The published first width is max(lengths). Only the index scan can
    # emit. Reusing that fact after each handoff saves a great deal of work
    # when a short selection from a long table is passed to a formatter.
    for name in ("gather", "framing", "histogram"):
        lib = f"{name}.lorlib"
        (tmp / lib).write_bytes((ROOT / "lib" / lib).read_bytes())
    triple = tmp / "gather-count.lor"
    triple.write_text('''use "gather.lorlib";
use "histogram.lorlib";
use "framing.lorlib";
plugin gather upto 4096 accept result == 0
  then histogram accept 1
  then stuffFrame accept 1
  publish with quota(Calls);
''')
    for src, small, large, steps in ((FRAME, 217, 290962, 73754),
                                     (triple, 318, 536763, 127010)):
        wasm = tmp / (src.stem + "-request.wasm")
        text = invoke("compile", src, wasm)
        original = wasm.read_bytes()
        bill = report(text)
        assert bill["ops"] == large
        for lens, cap in (("4096,1", small), ("1,4096", large)):
            opts = ("--lengths", lens, "--request-ops")
            receipt = invoke("certify", src, wasm, *opts, cap)
            expect(f"guest_ops<={cap}", receipt)
            expect(f"steps<={steps} cells<=16387 frames<=1 Calls<=1 intermediate<=4096", receipt)
            expect("--request-ops allows", invoke("certify", src, wasm, *opts, cap-1, reject=True))
        tight = wasm.with_suffix(".tight.wasm")
        invoke("compile", src, tight, "--lengths", "4096,1", "--request-ops", small)
        assert tight.read_bytes() == original
        meter = Module(original) if WABT else None
        rows, replies = [], []
        for table, indexes in (([0]*4096, [0]), ([0]*4096, [4096]), ([0], [0]*4096)):
            many = len(indexes) > 1
            payload = None if indexes[0] else wire(
                ([len(indexes)] + [0]*(len(indexes)-1)) if src == triple else [0]*len(indexes))
            middle = "4096,4096" if src == triple else 4096
            for r, _ in compare(src, wasm, (), meter, bill, rows, replies, [table, indexes],
                                [], (steps, 16387, middle), payload, full=False, pending=src == triple):
                if src == FRAME and payload is not None:
                    assert r.ops == (large if many else small)
        if NODE:
            assert engine(wasm, rows) == replies


def wordless(tmp):
    src, wasm = tmp / "copy.lor", tmp / "copy.wasm"
    base = COPY + "plugin copy upto 8 "
    for clause, why in [("", "must return a validity word"), ("accept result", "no word result")]:
        src.write_text(base + clause + PUBLISH)
        expect(why, invoke("check", src, reject=True))
    src.write_text(base + "accept 1" + PUBLISH)
    invoke("compile", src, wasm)
    expect("steps<=16 cells<=6", invoke("price", src, 3))
    expect("status=4 sent=[1,2,3]", invoke("trace", src, "--wasm", wasm, "1,2,3", 16, 6, 1, 1))
    src.write_text(base + "accept 0" + PUBLISH)
    invoke("certify", src, wasm, reject=True)
    expect("status=1 sent=none spent=0", invoke("run", src, "1,2,3", 16, 6, 1, 1))


def scope(tmp):
    src = tmp / "scope.lor"
    base = """fn local(word x) returns word steps infer { return x; }
stream copy(mut array d, array a, word result) returns word steps infer {
  let secret = 13;
  for v in a { emit d v; }
  return 0;
}
plugin copy upto 8 accept """
    # Even a parameter called result cannot shadow the actual return value.
    src.write_text(base + "select(result == 0, min(1, 7), 0)" + PUBLISH)
    expect("status=4 sent=[2,0,4]", invoke("trace", src, "2,0,4", 27, 6, 1, 1, 99))
    for expr, why in [
        ("secret", "only 'result'"), ("len(a)", "only 'result'"),
        ("result.field", "only 'result'"), ("$result", "word expression"),
        ("local(result)", "unknown word function"), ("", "word expression"),
        ("4294967296", "32-bit"), ("result == 0 == 1", "parenthesize"),
        ("1 accept 0", "duplicate 'accept'"),
        ("1 budget steps 100 width n", "after the stage budget"),
    ]:
        src.write_text(base + expr + PUBLISH)
        expect(why, invoke("check", src, reject=True))


def contracts(tmp):
    old, new, src = tmp / "old.lorlib", tmp / "new.lorlib", tmp / "client.lor"
    old.write_text(PICK)
    # The cheaper provider remembers only whether any miss occurred.
    fast = PICK.replace("misses + 1", "1").replace("8*len", "6*len")
    new.write_text(fast.replace("indexes", "keys").replace("table", "values"))
    base = 'use "old.lorlib";\n' + COPY + "plugin pick(t,k) upto 64 "
    pin = "budget steps 8*len(k)+5 width len(k)"
    test = " accept result == 0"
    last = " then copy budget steps 3*n+1 width n accept 1"
    swap = ("--replace", old, new)
    for clause, fee in [(pin, 0), (pin + test, 4)]:
        src.write_text(base + clause + PUBLISH)
        for t, k in [(0, 0), (1, 16), (32, 2)]:
            price = invoke("price", src, t, k)
            expect(f"steps<={8*k+9+fee} cells<={t+2*k}", price)
            assert price == invoke("price", src, t, k, *swap)
    src.write_text(base + pin + test + last + PUBLISH)
    expect("identical admission gates", invoke("relink", src, old, new))
    for extra in ((), swap):
        price = invoke("price", src, 3, 2, *extra)
        expect("steps<=40 cells<=9 frames<=1 Calls<=1 intermediate<=2", price)
        args = [src, "3,4,5", "--reader", "2,0"]
        expect("status=4 sent=[5,3]", invoke("trace", *args, 40, 9, 1, 1, *extra))
        expect("status=0", invoke("run", *args, 39, 9, 1, 1, *extra))
        miss = invoke("run", src, "3,4,5", "--reader", "3,4", 40, 9, 1, 1, *extra)
        expect("status=1 sent=none spent=0", miss)
    # Neither predicate's fee can cover a short stage budget.
    for under in [pin.replace("+5", "+4") + test + last, pin + test + last.replace("+1", "+0")]:
        src.write_text(base + under + PUBLISH)
        expect("pass step estimate", invoke("check", src, reject=True))
    # A constant predicate can adapt either signature. Relinking must still
    # compare the original library declarations before applying that predicate.
    src.write_text(base + "accept 1" + PUBLISH)
    new.write_text(PICK.replace(" returns word", "").replace("return misses;", ""))
    expect("changed stream signature", invoke("relink", src, old, new, reject=True))


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        tmp = Path(folder)
        gathered(tmp)
        request_bounds(tmp)
        wordless(tmp)
        scope(tmp)
        contracts(tmp)
