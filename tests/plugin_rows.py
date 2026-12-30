"""Exercise record loops, field order, handoff shapes and quotient prices."""
import argparse
import json
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

import source
from embedded import image as proof_image
from plugin_chain import compare as compare_single
from plugin_meter import MASK, Module
from plugin_readers import compile_checked
from plugin_values import APP, LIB, LIMITS, SAMPLE, compare
from plugins import EX, NODE, WABT, engine, expect, invoke, report

ROWS = EX / "allowance-rows.lor"
PROVIDER = ROWS.with_suffix(".lorlib")


def price(n, sinks):
    rows = n // 2
    return [32*rows*rows + 84*rows + 37 + 2*(len(sinks)-1), n + 6*rows, 1]


def denial_paths(folder):
    """Run each reachable denial at every length on the kernel-checked image."""
    path = folder / "allowance-rows-checked.wasm"
    path.write_bytes(proof_image("AllowanceRowsBytes"))
    cases = []
    for n in range(513):
        for axis, ops in enumerate([54, 66, 69]):
            budget = price(n, ["publish"])
            if budget[axis]:
                budget[axis] -= 1
                # At 512 words the gate takes the shorter, capped price arm.
                cases.append(([n, *budget, MASK, MASK], ops - 2*(n == 512), 5))
    for n in (513, 65536, 2**31-1, 2**31, MASK):
        cases.append(([n, MASK, MASK, MASK, MASK, MASK], 6, 2))
    if WABT:
        meter = Module(path.read_bytes())
        for args, ops, stack in cases:
            queries, attempts = [], []
            r = meter.run([], args, queries=queries, attempts=attempts)
            assert (r.status, r.sent, r.loads, r.stores) == (0, None, 0, 0), (args, r)
            assert (r.ops, r.stack, r.control) == (ops, stack, 1), (args, r)
            assert not queries and not attempts
    if NODE:
        code = """
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
const fail = () => assert.fail('unexpected host call')
const imports = {lorenz: {publish: fail, limits: fail}}
const {instance: {exports: {memory,run}}} = await WebAssembly.instantiate(readFileSync(process.argv[1]), imports)
const page = new Uint8Array(memory.buffer).fill(0xab)
for (const args of JSON.parse(readFileSync(0, 'utf8'))) assert.equal(run(...args), 0)
assert(page.every(x => x === 0xab))
"""
        subprocess.run([NODE, "--input-type=module", "-e", code, path], check=True,
                       timeout=30, text=True, input=json.dumps([args for args, _, _ in cases]))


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


ACCESS = """stream touch(mut array dst {payee,total,limit}, array batch {payee,amount},
             word i) returns word steps infer {
  emit dst {payee = 7, total = 5, limit = 8};
  emit dst {payee = 9, total = 10, limit = 12};
  let amount = 0;
  let hit = i;
  if index x = i in batch.amount {
    set amount = x;
    if index k = i in batch.payee { set amount = amount + k; }
  } else { set amount = 99; }
  update dst[hit].total as old = old + amount + hit into hit;
  emit dst {payee = i, total = amount, limit = hit};
  return 1;
}
plugin touch upto 8 publish with quota(Calls);
"""


def field_access(folder):
    src, wasm = folder / "touch.lor", folder / "touch.wasm"
    for old, new, why in [
            ("in batch.amount", "in batch", "requires a field name"),
            ("in batch.amount", "in batch.other", "unknown field"),
            ("batch {payee,amount}", "batch", "no named fields"),
            ("dst[hit].total", "dst[hit]", "requires a field name"),
            ("dst[hit].total", "dst[hit].amount", "unknown field"),
            ("as old", "as amount", "duplicate stream name"),
            ("into hit", "into i", "not writable"),
            ("set amount = 99", "set amount = x", "unknown word"),
            ("limit = hit", "limit = old", "unknown word")]:
        src.write_text(ACCESS.replace(old, new))
        expect(why, invoke("check", src, reject=True))

    # Each nontrivial ordinal adds two steps once. Sharing the result
    # between the overflow test and address calculation avoids a second charge.
    src.write_text(ACCESS.replace("dst[hit]", "dst[hit + 1]").replace("index x = i", "index x = i + 1"))
    expect("steps<=94", invoke("price", src, 6))

    src.write_text(ACCESS)
    meter, bill = compile_checked(src, wasm, 1, limit=8)
    rows, replies = [], []
    # 2*i + 1 wraps to 1 and 3*i + 1 wraps to 0 or 2 on the large
    # ordinals below. A miss must not touch either array.
    for xs, i in [([], 0), ([11, 12, 13], 0)] + [
            ([11, 12, 13, 14, 15, 16], n)
            for n in (0, 1, 2, 3, 0x80000000, 0x55555555, 0xaaaaaaab, MASK)]:
        valid = len(xs) % 2 == 0
        found = valid and 2*i < len(xs)
        amount = sum(xs[2*i:2*i+2]) if found else 99
        out = [7, 5, 8, 9, 10, 12, i, amount, int(i < 2)]
        reads = [(0, 8*i + 4), (0, 8*i)] if found else []
        if valid and i < 2:
            out[3*i+1] += amount + i
            reads.append((-1, 4*(8 + 3*i + 1)))
        for r, seen in compare_single(src, wasm, (), meter, bill, rows, replies, [xs], [i],
                                      (90, len(xs)+9, None), out if valid else None,
                                      full=i == 1, pending=True):
            assert seen == reads and r.stores == (9 + int(i < 2) if valid else 0)
    if NODE:
        assert engine(wasm, rows) == replies

    # An odd position still refers to the containing pair. A large shift
    # gives zero. Both bounds and the masked update fit without a guard.
    for shift, cost, total, amount in [(1, 70, 40, 27), (MASK, 74, 36, 23)]:
        src.write_text(ACCESS.replace("= i in batch", f"= i >> {shift} in batch")
                             .replace("dst[hit]", "dst[hit & 1]"))
        expect(f"steps<={cost}", invoke("price", src, 6))
        expect(f"sent=[7,5,8,9,{total},12,3,{amount},1]",
               invoke("trace", src, "11,12,13,14,15,16", cost, 15, 1, 1, 3))

    # Literal and bounded ordinals compile to the same bytes as word indices.
    for n, (ordinal, index) in enumerate([("1", "4"), ("hit & 255", "(hit & 255) * 3 + 1")]):
        field = f"dst[{ordinal}].total"
        src.write_text(ACCESS.replace("dst[hit].total", field))
        named = folder / f"named-{n}.wasm"
        invoke("compile", src, named)
        flat = src.read_text().replace("dst {payee,total,limit}", "dst").replace(field, f"dst[{index}]")
        for a, b, c in [(7, 5, 8), (9, 10, 12), ("i", "amount", "hit")]:
            flat = flat.replace(f"emit dst {{payee = {a}, total = {b}, limit = {c}}};",
                                f"emit dst {a}; emit dst {b}; emit dst {c};")
        src.write_text(flat)
        raw = folder / f"flat-{n}.wasm"
        invoke("compile", src, raw)
        assert named.read_bytes() == raw.read_bytes()


def pending_reads(folder):
    # Zero is committed, one is pending and two holds a discarded word.
    plain = """stream watch(mut array dst, array input, word i) returns word steps infer {
  emit dst 5; finish dst 1;
  emit dst 6; emit dst 7; finish dst 0; emit dst 8;
  let answer = 99;
  if index x = i in dst { set answer = x; }
  emit dst answer;
  return 1;
}
plugin watch upto 4 publish with quota(Calls);
"""
    # The literal overflow eliminates the whole impossible binding. The
    # dynamic probe must also miss if its word address would wrap.
    records = """stream probe(mut array dst {key,total,limit}, array input, word i) returns word steps infer {
  emit dst {key = 7, total = 11, limit = 5};
  emit dst {key = 8, total = 17, limit = 6};
  let answer = 99;
  if index x = i in dst.total { set answer = x; }
  let bad = 0;
  if index impossible = 0x55555555 in dst.total { set bad = impossible; }
  else { set bad = 1; }
  emit dst {key = i, total = answer, limit = bad};
  return 1;
}
plugin probe upto 4 publish with quota(Calls);
"""
    src = folder / "pending.lor"
    for old, new, why in [
            ("in dst.total", "in dst", "requires a field name"),
            ("in dst.total", "in dst.missing", "unknown field"),
            ("set answer = x", "set x = 0", "not writable"),
            ("let bad = 0", "let bad = x", "unknown word")]:
        src.write_text(records.replace(old, new))
        expect(why, invoke("check", src, reject=True))

    for program, price in [(plain, (37, 5, None)), (records, (55, 9, None))]:
        wasm = folder / ("words.wasm" if program == plain else "fields.wasm")
        src.write_text(program)
        meter, bill = compile_checked(src, wasm, 1, limit=4)
        rows, replies = [], []
        for i in (0, 1, 2, 0x55555555, 0xaaaaaaab, MASK):
            if program == plain:
                offset, writes = (1 if i == 1 else None), 5
                out = [5, 8, 8 if i == 1 else 99]
            else:
                offset, writes = (3*i + 1 if i < 2 else None), 9
                out = [7, 11, 5, 8, 17, 6, i, (11, 17)[i] if i < 2 else 99, 1]
            loads = [] if offset is None else [(-1, 4*(4+offset))]
            for r, seen in compare_single(src, wasm, (), meter, bill, rows, replies, [[]], [i],
                                          price, out, full=i == 1, pending=True):
                assert seen == loads and r.stores == writes
        if NODE:
            assert engine(wasm, rows) == replies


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
        field_access(Path(tmp))
        pending_reads(Path(tmp))
        paired(Path(tmp))
        payments(Path(tmp))
        denial_paths(Path(tmp))
    print("Checked record fields, pending updates, grouped output, entry guards and nested record prices")
