"""Replacements that promise identical admission, publication and spending."""
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

from plugin_delta import BOTH, CODEC, DECODE, ENCODE, encode
from plugin_meter import MASK
from plugin_readers import node
from plugins import NODE, SWAP, ENTRY, engine, expect, invoke

AGREES = "identical admission gates and offers"
UNKNOWN = "cannot prove matching output and next state"


def provider(tmp, name, text):
    path = tmp / (name + ".lorlib")
    path.write_text(text)
    return path


def strict(tmp, client, old, new, name):
    expect(AGREES, invoke("relink", client, old, new, "--same"))
    extra = ("--replace", old, new, "--same")
    wasm = tmp / (name + ".wasm")
    assert invoke("compile", client, wasm, *extra) == invoke("certify", client, wasm, *extra)
    return wasm


def codec(tmp):
    # Reuse each binary on fresh inputs after the proof. Swapping
    # operands also changes the instructions in the compiled module.
    src = CODEC.read_text()
    renamed = provider(tmp, "renamed", src.replace("previous + sample", "sample + previous")
                       .replace("previous + delta", "delta + previous")
                       .replace("previous", "last").replace("buf", "data")
                       .replace("delta", "item").replace("sample", "reading"))
    stale = provider(tmp, "stale", src.replace("set previous = delta;", "set previous = previous;"))
    wrong = provider(tmp, "wrong", src.replace("previous + delta", "previous - delta"))
    for client in (ENCODE, DECODE, BOTH):
        strict(tmp, client, CODEC, renamed, client.stem)
    # Only the encoder is observable to this client.
    expect(AGREES, invoke("relink", ENCODE, CODEC, stale, "--same"))
    for client in (DECODE, BOTH):
        for bad in (stale, wrong):
            expect("identical admission gates)", invoke("relink", client, CODEC, bad))
            expect(UNKNOWN, invoke("relink", client, CODEC, bad, "--same", reject=True))
            path = tmp / "do-not-overwrite.wasm"
            path.write_bytes(b"unrelated")
            expect(UNKNOWN, invoke("compile", client, path, "--same", "--replace", CODEC, bad,
                                   reject=True))
            assert path.read_bytes() == b"unrelated"
    # Require the check during certification too. An already compiled
    # and certified replacement may still have different behavior.
    old, good, bad = tmp / "original.wasm", tmp / "delta-roundtrip.wasm", tmp / "stale.wasm"
    invoke("compile", BOTH, old)
    assert old.read_bytes() != good.read_bytes()
    change = ("--replace", CODEC, stale)
    invoke("compile", BOTH, bad, *change)
    invoke("certify", BOTH, bad, *change)
    expect(UNKNOWN, invoke("certify", BOTH, bad, *change, "--same", reject=True))
    request = ("1,8,4", 72, 9, 1, 1, 2, 2)
    expect("sent=[1,8,4]", invoke("trace", BOTH, "--wasm", good, *request, "--replace",
                                  CODEC, renamed, "--same"))
    expect("sent=[1,9,4294967294]", invoke("trace", BOTH, "--wasm", bad, *request, *change))
    if NODE:
        run = node(good, *request, "--certify", BOTH, "--replace", CODEC, renamed, "--same")
        assert run == dict(sent=[1, 8, 4], status=4, spent=1, remaining=0)
        dst = tmp / "no-offer.bin"
        expect(UNKNOWN, node(bad, *request, "--write-u32le", dst, "--certify", BOTH,
                             *change, "--same", reject=True))
        assert not dst.exists()
    # Rewiring is sequential. A later swap cannot mask a failed first one.
    invoke("check", BOTH, "--replace", CODEC, renamed, "--replace", renamed, CODEC, "--same")
    expect(UNKNOWN, invoke("check", BOTH, *change, "--replace", stale, CODEC, "--same", reject=True))
    expect(UNKNOWN, invoke("check", BOTH, "--replace", CODEC, renamed, "--same",
                           "--replace", renamed, stale, reject=True))
    return old, good, bad

def replay(original, equivalent, stale):
    rows, expected, wrong = [], [], []
    for n in range(5):
        for p, *xs in product((0, 1, 8, MASK), repeat=n+1):
            rows.append((xs, [20*n+12, 3*n, 1, 1, p, p], True))
            expected.append(dict(status=4, sent=xs, remaining=0, spent=1))
            wrong.append(dict(status=4, sent=[(d+p) & MASK for d in encode(xs, p)],
                              remaining=0, spent=1))
    assert expected[:20] == wrong[:20]
    if NODE:
        assert engine(original, rows) == engine(equivalent, rows) == expected
        assert engine(stale, rows) == wrong
    nbad = sum(x != y for x, y in zip(expected, wrong))
    assert (nbad, len(rows)) == (1296, 1364)
    print(f"Checked {len(rows)} round trips, stale state differs on {nbad}")


def streams(tmp):
    src = """export shift;
stream shift(mut array d, array src, word p) budget steps 60*n + 2 width n {
  for x in src {
    let t = x;
    if x < p { set t = p; }
    emit d t + len(src);
  }
}
"""
    text = 'use "shift.lorlib";\nplugin shift upto 12 accept 1 publish with quota(Calls);\n'
    path = tmp / "shift.lor"
    path.write_text(text)
    base = provider(tmp, "shift", src)
    changed = src.replace("t + len(src)", "len(src) + t").replace("src", "data")
    good = provider(tmp, "commuted", changed)
    wasm = strict(tmp, path, base, good, "shift")
    expect("sent=[5,11,7]", invoke("trace", path, "--wasm", wasm, "1,8,4", 188, 6, 1, 1, 2,
                                   "--replace", base, good, "--same"))
    wrong = provider(tmp, "reversed", src.replace("x < p", "x > p"))
    expect(UNKNOWN, invoke("relink", path, base, wrong, "--same", reject=True))
    cheap = provider(tmp, "cheaper", changed.replace("60*n", "40*n"))
    expect("admission preserved", invoke("relink", path, base, cheap))
    expect("cannot prove identical admission", invoke("relink", path, base, cheap, "--same",
                                                      reject=True))
    # With a pinned price, that same provider preserves the old denial.
    path.write_text(text.replace("accept 1", "budget steps 60*n + 2 width n accept 1"))
    fixed = strict(tmp, path, base, cheap, "pinned")
    expect("status=0 sent=none spent=0 remaining=1",
           invoke("trace", path, "--wasm", fixed, "1,8,4", 128, 6, 1, 1, 2,
                  "--same", "--replace", base, cheap))
    # A decoder with conditional emissions needs a separate proof.
    expect("cannot prove matching offers", invoke("check", ENTRY, *SWAP, "--same", reject=True))
    expect("--same requires --replace", invoke("check", path, "--same", reject=True))
    expect("duplicate --same", invoke("check", path, "--same", "--replace", base, cheap,
                                      "--same", reject=True))
    expect("expected --replace", invoke("check", path, "--replace", base, "--same", reject=True))


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        folder = Path(directory)
        replay(*codec(folder))
        streams(folder)
    print("Checked matching offers, carried state, preserved denials and host certification")
