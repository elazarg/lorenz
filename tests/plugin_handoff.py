"""Charge a private result by a checked word bound before reading either array."""
import json
from itertools import product
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from plugin_chain import compare
from plugin_meter import MASK, Module
from plugin_readers import node
from plugins import EX, NODE, WABT, engine, expect, invoke, report
from source import CLI, ROOT

PICK = EX / "topk-count.lor"
WINDOW = EX / "window.lor"

# The second bound uses a different local position and follows both
# a prior pair of words and an extra length in the exported ABI.
COPIES = """export copies;
stream copies(mut array out, array xs, word tag, word requested) returns word steps infer {
  let n = min(requested, len(xs));
  repeat min(n,7) { emit out tag; }
  return 1;
}
"""
CLIENT = """use "copies.lorlib";
stream suffix(mut array out, array xs, array ys, word requested) returns word steps infer {
  let n = min(requested, len(xs));
  let i = 0;
  repeat min(n,7) {
    if index x = i in xs { emit out x; }
    set i = i + 1;
  }
  return 1;
}
stream echo(mut array out, array xs) steps infer {
  for x in xs { emit out x; }
}
plugin copies upto 16 width <= arg(1)
  then suffix width <= arg(0)
  then echo accept 1 publish with quota(Calls);
"""


def csv(ns):
    return ",".join(map(str, ns))


def run(tmp, src, requests):
    wasm = tmp / (src.stem + ".wasm")
    text = invoke("compile", src, wasm, "--pages", 1)
    assert text == invoke("certify", src, wasm, "--pages", 1)
    bill = report(text)
    meter = Module(wasm.read_bytes()) if WABT else None
    rows, replies = [], []
    for inputs, args, price, out in requests:
        large = len(inputs[0]) > 16
        for _ in compare(src, wasm, (), None if large else meter, bill, rows, replies,
                         inputs, args, price, out, priced=True, pending=src == PICK):
            pass
    if NODE:
        assert engine(wasm, rows) == replies
    print(f"{src.name} checked {len(rows)} word-priced requests")
    return wasm


def several():
    for n, p in [(0, 1), (2, 4), (9, 4)]:
        for x, y in product((0, 2, 5, MASK), repeat=2):
            a = min(n, 7, x)
            b = min(max(a, p), 7, y)
            copies = 2*min(n, 7) + 2*min(n+1, 7) + 11
            m = max(a, p)
            suffix = 9*min(m, 7) + 2*min(m+1, 7) + 13
            price = (copies + suffix + 11 + 3*b, n + p + b + max(a, b), f"{a},{b}")
            yield [[0]*n, [1]*p], [42, x, y], price, [42]*min(a, y)


def providers(tmp):
    client = tmp / "several.lor"
    lib = tmp / "copies.lorlib"
    lib.write_text(COPIES)
    client.write_text(CLIENT)
    wasm = run(tmp, client, several())
    renamed = tmp / "renamed.lorlib"
    renamed.write_text(COPIES.replace("requested", "count"))
    expect("identical admission gates", invoke("relink", client, lib, renamed))
    invoke("certify", client, wasm, "--replace", lib, renamed, "--lengths", "9,4", "--words", "42,5,2")
    wrong = tmp / "wrong.lorlib"
    wrong.write_text(COPIES.replace("min(requested,", "min(tag,"))
    # The ordinary module signature still fits. The client needs a stronger fact.
    invoke("check", wrong, "--against", lib)
    expect("cannot prove 'copies' scratch width <= arg(1)",
           invoke("relink", client, lib, wrong, reject=True))
    for change, why in [("arg(0)", "cannot prove"), ("arg(2)", "no word argument"),
                        ("arg(-1)", "expected the position")]:
        client.write_text(CLIENT.replace("arg(1)", change))
        expect(why, invoke("check", client, reject=True))
    client.write_text(CLIENT.replace("accept 1 publish", "accept 1 width <= arg(0) publish"))
    expect("'echo' has no word argument", invoke("check", client, reject=True))


def application(src):
    for n in (0, 3, 16, 4096):
        data = ([MASK, 7, 0, 7, 3, 0, 12, 2] * 512)[:n]
        cases = [(0, 0), (0, 8), (0, 513), (0, MASK)] if n < 4096 else [(0, 8)]
        if src == WINDOW:
            cases.extend([(n, 0), (n, 1), (MASK, 1), (1, 2)])
        for start, k in cases:
            m = min(n, k, 512)
            out = None
            if src == PICK:
                steps, args = 240*n + m*(11*m + 16) + 2668, [k]
                if k <= 512:
                    out = sorted(data, reverse=True)[:k]
            else:
                scan = 10*min(n, 512) + 2*min(n+1, 512) + 29
                steps, args = scan + 11 + m*(10*m + 14), [start, k]
                if k <= 512 and start + k <= n:
                    out = list(dict.fromkeys(data[start:start+k]))
            yield [data], args, (steps, n + 2*m, m), out


def binding(tmp, wasm):
    req = ["certify", PICK, wasm, "--lengths", 4096]
    expect("n=4096 any-words steps<=3877484 cells<=5120", invoke(*req))
    expect("requires --words", invoke(*req, "--quote-json", reject=True))
    tight = [*req, "--words", 8, "--quote-json"]
    q = json.loads(invoke(*tight))
    assert q["schema"] == "lorenz.plugin.v2" and q["words"] == [8] and q["lengths"] == [4096]
    assert q["source"] == dict(steps=986540, cells=4112, frames=1, calls=1)
    cap = q["guest"]["ops"]
    assert cap == 2809939
    invoke(*tight, "--request-ops", cap)
    for args in [(*tight, "--request-ops", cap-1), (*req, "--request-ops", cap),
                 (*req, "--words", 512, "--request-ops", cap)]:
        expect("--request-ops allows", invoke(*args, reject=True))
    for args in [(*req, "--words", "1,2"), (*req, "--words", "-"), (*tight, "--words", "9"),
                 ("target", PICK, "--words", "8"), (*req, "--words", MASK+1)]:
        invoke(*args, reject=True)
    # Same module, same array length, exact grant and first shortfall.
    data = tmp / "zeros.bin"
    data.write_bytes(bytes(4096))
    exact = [986540, 4112, 1, 1]
    for i, axis in enumerate(("steps", "cells", "frames")):
        grant = exact.copy()
        grant[i] -= 1
        text = invoke("trace", PICK, "--wasm", wasm, "--bytes", data, *grant, 8)
        expect("status=0 sent=none spent=0", text)
        expect("work=0 cells=0 frames=0", text)
        assert int(text.split("ops=")[1].split()[0]) <= q["guest"]["denialOps"][axis]
    if NODE:
        flags = ["--certify", PICK, "--words", 8, "--request-ops", cap]
        assert node(wasm, "--bytes", data, *exact, 8, *flags)["sent"] == [0]*8
        expect("word arguments differ", node(wasm, "--bytes", data, *exact, 9, *flags, reject=True))
        assert node(wasm, "--bytes", data, *exact, 9)["status"] == 0
        subprocess.run([NODE, ROOT / "tests/plugin_words.mjs"], cwd=ROOT, check=True,
                       timeout=20, env=dict(os.environ, LORENZ=str(CLI)))


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        tmp = Path(folder)
        providers(tmp)
        run(tmp, WINDOW, application(WINDOW))
        binding(tmp, run(tmp, PICK, application(PICK)))
