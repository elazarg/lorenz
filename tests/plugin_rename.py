"""Strict replacement across renamed external slots and nested stream scopes."""
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from source import expect, invoke

NESTED = """export collect;
fn bump(word n) returns word steps infer { return n + 1; }
stream collect(mut array out, array left, array right, word base, word bias)
    returns word steps infer {
  let total = base;
  let spare = bias;
  for x in left limit min(base,3) {
    for y in right {
      if index item = x in right {
        emit out item + total + len(left);
        emit out y + spare;
        set total = bump(total);
      }
      if y == 0 { break; }
    }
  }
  return len(right) != bias;
}
"""

QUERY = """export collect;
fn rank(array table, word key) returns word steps infer {
  let position = 0;
  partition item in table while item < key into position;
  return position;
}
stream collect(mut array out, array left, array right, word base, word bias)
    returns word steps infer {
  let position = 0;
  let hit = 0;
  for x in left, y in right prefer x <= y as item {
    call rank(right, item + base) into position;
    emit out position;
    update out[0] as old = old + item into hit;
  }
  finish out hit;
  return bias;
}
"""


def rename(text):
    # The loan and caller rename shared spellings independently.
    helpers, body = text.split("stream collect")
    helpers = helpers.replace("position", "cursor").replace("item", "sample")
    text = helpers + "stream collect" + body
    # Swap names simultaneously, so aliases can be cyclic.
    names = dict(left="right", right="left", base="bias", bias="base", x="y", y="x",
                 total="spare", spare="total", item="value", hit="ok", old="prior",
                 position="ranked", table="data", key="threshold", out="dst", n="w")
    return re.sub(r"\b\w+\b", lambda m: names.get(m[0], m[0]), text)


def check(tmp, name, text, outputs, changes):
    client, old, new = (tmp / file for file in ("client.lor", "old.lorlib", "new.lorlib"))
    client.write_text('use "old.lorlib"; plugin collect upto 8 publish with quota(Calls);')
    old.write_text(text)
    new.write_text(rename(text))
    expect("identical admission gates and offers", invoke("relink", client, old, new, "--same"))
    flags = ("--replace", old, new, "--same")
    wasm = tmp / (name + ".wasm")
    assert invoke("compile", client, wasm, *flags) == invoke("certify", client, wasm, *flags)
    inputs = [("-", "0"), ("0,1", "3,5,7"), ("0,4,1", "0,3")]
    for (left, right), sent in zip(inputs, outputs, strict=True):
        request = (left, "--reader", right, 100000, 1000, 1, 1, 4, 1)
        answer = invoke("run", client, *request)
        expect("sent=" + sent, answer)
        replay = invoke("trace", client, "--wasm", wasm, *request, *flags)
        assert replay.splitlines()[0] == answer
    for before, after in changes:
        assert text.count(before) == 1
        new.write_text(rename(text.replace(before, after)))
        expect("identical admission gates", invoke("relink", client, old, new))
        expect("cannot prove matching", invoke("relink", client, old, new, "--same", reject=True))


def private_loops(tmp):
    # Active loops need distinct slots, but a sibling can recycle either name.
    client, old, new = (tmp / x for x in ("local.lor", "reuse.lorlib", "distinct.lorlib"))
    text = """export gather;
stream gather(mut array out, array a, array b) returns word steps infer {
  for x in a {
    for y in b {
      if y == 0 { break; }
      emit out x + y;
    }
  }
  for y in a { emit out y; }
  for x in b { emit out x; }
  return 1;
}
"""
    distinct = text.replace("for y in a { emit out y;", "for z in a { emit out z;").replace(
        "for x in b { emit out x;", "for t in b { emit out t;")
    old.write_text(text)
    new.write_text(distinct)
    for before, after in [(old, new), (new, old)]:
        client.write_text(f'use "{before.name}"; plugin gather upto 4 publish with quota(Calls);')
        flags = ("--replace", before, after, "--same")
        expect("identical admission gates and offers", invoke("relink", client, before, after, "--same"))
        image = tmp / f"{after.stem}.wasm"
        assert invoke("compile", client, image, *flags) == invoke("certify", client, image, *flags)
        for a, b, words in [("-", "3", "[3]"), ("2", "-", "[2]"),
                            ("2,5", "1,0,7", "[3,6,2,5,1,0,7]")]:
            run = (a, "--reader", b, 10000, 100, 1, 1)
            receipt = invoke("trace", client, "--wasm", image, *run, *flags)
            expect("sent=" + words, receipt)
            assert receipt.splitlines()[0] == invoke("run", client, *run)
    client.write_text('use "reuse.lorlib"; plugin gather upto 4 publish with quota(Calls);')
    for bad in [distinct.replace("x + y", "x + x"), distinct.replace("y == 0", "x == 0")]:
        new.write_text(bad)
        expect("identical admission gates", invoke("relink", client, old, new))
        expect("cannot prove matching", invoke("relink", client, old, new, "--same", reject=True))


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        private_loops(Path(directory))
        rows = ["none", "[9,4,10,6,11,8,14,4,15,6,16,8]", "[7,1,11,1]"]
        check(Path(directory), "nested", NESTED, rows, [
            ("len(left)", "len(right)"), ("for y in right", "for y in left"),
            ("item = x in right", "item = x in left"), ("set total", "set spare"),
            ("len(right) != bias", "len(right) != base"), ("n + 1", "n - 1"),
        ])
        counts = ["[1]", "[17,1,2,3,3]", "[10,2,2,2,2]"]
        check(Path(directory), "query", QUERY, counts, [
            ("x <= y", "x >= y"), ("item < key", "item <= key"),
            ("item + base", "item + bias"), ("old + item", "old + position"),
        ])
    print("Checked stream slot renaming and rejected changed accesses, bindings and helpers")
