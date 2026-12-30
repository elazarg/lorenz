"""Check bounded reader visits against the exact loads and delivered words."""
from pathlib import Path
from tempfile import TemporaryDirectory

from plugin_chain import compare, compile_checked as compile_chain
from plugin_meter import MASK
from plugin_readers import compile_checked
from plugins import NODE, engine, expect, invoke

PUBLISH = "plugin take upto 1024 accept 1 publish with quota(Calls);"
ECHO = """stream echo(mut array dst, array xs) steps infer {
  for x in xs { emit dst x; }
}
plugin take upto 1024 accept 1 width <= arg(0) then echo accept 1 publish with quota(Calls);
"""

NESTED = """stream walk(mut array dst, array reverse, array table, word requested) steps infer {
  let count = requested;
  for x in reverse limit min(count,4) {
    set count = 0;
    for y in reverse table limit min(x,2) {
      if y == x { break; }
      emit dst y;
    }
    emit dst x;
    if x == 2 { break; }
  }
  for x in reverse { emit dst x; break; }
}
plugin walk upto 1024 accept 1 publish with quota(Calls);
"""


def take(head, reader="history"):
    return f"""stream take(mut array dst, array {reader}, word count) steps infer {{
  for x in {head} {{ emit dst x; }}
}}
"""


def replay(tmp, name, source, cases, *, readers=1, chain=False):
    src, wasm = tmp / f"{name}.lor", tmp / f"{name}.wasm"
    src.write_text(source)
    if chain:
        meter, bill = compile_chain(src, wasm, 1, 1, 6, 1024, 1024)
    else:
        meter, bill = compile_checked(src, wasm, readers, limit=1024)
    rows, replies = [], []
    for i, (inputs, count, price, out, expected) in enumerate(cases):
        for r, reads in compare(src, wasm, (), meter, bill, rows, replies, inputs, [count],
                                price, out, full=i == 0, priced=chain):
            assert reads == expected
            assert r.stores == len(out) * (2 if chain else 1)
    if NODE:
        assert engine(wasm, rows) == replies
    print(f"Checked {len(rows)} grants for {name}")
    return bill


def backwards(limited):
    for xs, count in [([7, 0, MASK, 7], 2), ([2, 3], 0), ([9, 5], MASK), ([], MASK)]:
        n = len(xs)
        k = min(n, count) if limited else n
        price = (11*n + 15 if limited else 7*n + 11, 2*n, None)
        yield [xs], count, price, xs[::-1][:k], [(0, 4*(n-1-i)) for i in range(k)]


def forwards(cap):
    # The consumer may only read the prefix actually produced. Even a
    # static zero cap must admit the producer's width <= arg(0) promise.
    for n, count in [(5, 2), (3, 0), (513, MASK)]:
        k = min(n, count, cap)
        xs = list(range(n))
        steps = 20 + 9*min(n, cap) + 2*min(n+1, cap) + 3*k
        reads = [(reader, 4*i) for reader in (0, 1) for i in range(k)]
        yield [xs], count, (steps, n+2*k, k), xs[:k], reads


def nested(tmp):
    # Clearing count cannot shorten the outer scan. An inner break resumes
    # it. The outer break still lets the next loop bind a fresh x.
    cases = [
        ([[3, 2, 7], [8, 2, 3]], MASK, (254, 21, None), [3, 3, 2, 3],
         [(0, 0), (1, 8), (0, 4), (1, 8), (1, 4), (0, 0)]),
        ([[1, 4, 5], [5, 6]], 2, (254, 20, None), [6, 1, 6, 5, 4, 1],
         [(0, 0), (1, 4), (0, 4), (1, 4), (1, 0), (0, 0)]),
    ]
    replay(tmp, "nested", NESTED, cases, readers=2)


def reject(tmp):
    src = tmp / "bad.lor"
    for head, why in [("reverse history, y in history", "single reader scan"),
                      ("history limit 2, y in history", "single reader scan"),
                      ("history, y in history limit 2", "found 'limit'"),
                      ("history, y in reverse history", "unknown stream reader"),
                      ("history limit x", "unknown word 'x'")]:
        src.write_text(take(head) + PUBLISH)
        expect(why, invoke("check", src, reject=True))
    src.write_text(take("reverse history").replace("emit dst x;", "set x = 0;") + PUBLISH)
    expect("not writable stream state", invoke("check", src, reject=True))


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        tmp = Path(folder)
        tail = replay(tmp, "tail", take("reverse history limit count") + PUBLISH, backwards(True))
        # A reader named limit follows the modifier. NESTED uses reverse as a reader.
        full = take("reverse limit", reader="limit")
        rev = replay(tmp, "reverse", full + PUBLISH, backwards(False))
        assert rev["ops"] < tail["ops"] < 35000
        for cap in (512, 0):
            prefix = take(f"history limit min(count,{cap})")
            replay(tmp, f"prefix{cap}", prefix + ECHO, forwards(cap), chain=True)
        nested(tmp)
        reject(tmp)
