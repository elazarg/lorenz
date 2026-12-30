"""Check public concatenation through procedure calls and provider replacement."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

import source
from source import ROOT, expect, invoke

APPEND = ROOT / "lib/append.lorlib"
PROMISE = "ensures dst.left.contents == dst.contents ++ src.contents"
PROGRESS = "ensures dst.left when dst.spare >= src.length && src.length <= 4294967295"

COLLECT = """use "append.lorlib";
linear Bag = array measure count = length sequence items = contents sequence values = contents;
proc collect(array out, Bag a, Bag b, word marker)
    returns (((array | array) | array) out, array a, array b)
    ensures out.right.contents == out.contents
    ensures out.left.right.contents == out.contents ++ b.items
    ensures out.left.left.contents == out.contents ++ b.items ++ a.items ++ [marker,0xff]
    ensures a.contents == a.items
    ensures b.contents == b.items {
  open a; open b;
  call appendAll(out, b);
  match out {
    left {
      call appendAll(out, a);
      match out {
        left  { push out marker; push out 255; left out array; }
        right { right out array; }
      }
      left out array;
    }
    right { right out (array | array); }
  }
}
"""
REPLAY = """use "collect.lorlib";
proc replay(array x, Bag a, Bag b)
    returns (((array | array) | array) x, array a, array b)
    ensures x.left.left.contents == x.contents ++ a.items ++ b.items ++ [17,255]
    ensures x.left.left.length >= a.count + 2
    ensures x.left.left.length >= b.count + 2
    ensures x.left.left.length >= x.length + 2 {
  call collect(x, b, a, 17) as (x, b, a);
}

proc fixed(array out) returns ((array | array) out, array data)
    ensures out.left.length == out.length + 2
    ensures out.left.contents == out.contents ++ [7,8] {
  array data; push data 7; push data 8;
  call appendAll(out, data);
}

proc clone(array src) returns ((array | array) out, array src)
    ensures out.left.length == src.length
    ensures out.left.contents == src.contents {
  array out; call appendAll(out, src);
}
"""


def provider(tmp):
    original = APPEND.read_text()
    path = tmp / "append.lorlib"
    expect(PROMISE, invoke("interface", APPEND))
    # A private helper and its scan variable can both change names.
    renamed = original.replace("copyWords", "scan").replace("for x in", "for v in")
    path.write_text(renamed.replace("emit dst x;", "emit dst v;"))
    invoke("check", path, "--against", APPEND)

    # Identical widths, prices and refusal guarantees allow a different payload
    # only when the public contract omits the contents of the committed result.
    weak = tmp / "weak.lorlib"
    weak.write_text(original.replace(PROMISE, ""))
    zeros = original.replace("emit dst x;", "emit dst 0;")
    path.write_text(zeros)
    expect("cannot prove " + PROMISE, invoke("check", path, reject=True))
    path.write_text(zeros.replace(PROMISE, ""))
    assert invoke("interface", path) == invoke("interface", weak)
    assert invoke("price", path, "appendAll", 3) == invoke("price", APPEND, "appendAll", 3)
    invoke("check", path, "--against", weak)
    invoke("check", APPEND, "--against", weak)
    expect("does not preserve " + PROMISE, invoke("check", path, "--against", APPEND, reject=True))

    pool = tmp / "read.lor"
    pool.write_text("""use "append.lorlib";
pool {
  array dst; push dst 9;
  array src; push src 7; push src 0xffffffff;
  call appendAll(dst, src);
  match dst { left {} right {} }
  drop dst; drop src;
}
""")
    for code, result in [(path.read_text(), "9,0,0"), (original, "9,7,4294967295")]:
        path.write_text(code)
        invoke("verify", pool, 100, 8, 2, "--drops", result, "7,4294967295")
        expect("drop length=1 capacity=1 words=[9]", invoke("trace", pool, 100, 6, 2))


def progress(tmp):
    """A success condition and a payload condition exclude different providers."""
    original = APPEND.read_text()
    provider = tmp / "append.lorlib"
    expect(PROGRESS, invoke("interface", APPEND))
    weak = tmp / "conditional.lorlib"
    weak.write_text(original.replace(PROGRESS, ""))
    refusal = original.split("  call copyWords")[0] + "  right dst array;\n}\n"
    provider.write_text(refusal.replace(PROGRESS, ""))
    invoke("check", provider, "--against", weak)
    expect("does not preserve " + PROGRESS, invoke("check", provider, "--against", APPEND, reject=True))
    provider.write_text(refusal)
    expect("cannot prove " + PROGRESS, invoke("check", provider, reject=True))

    # An easier precondition gives a stronger promise to a replacement client.
    provider.write_text(original.replace(">= src.length", ">= src.length + 1"))
    invoke("check", APPEND, "--against", provider)
    invoke("check", provider, "--against", APPEND, reject=True)

    # Owner observations are natural numbers. Stream plans must fit a word.
    for change in ("dst.spare >= src.length", "dst.spare >= src.length - 1 && src.length <= 99",
                   "dst.spare >= src.spare && src.length <= 2"):
        provider.write_text(original.replace(PROGRESS, "ensures dst.left when " + change))
        expect("cannot prove ensures dst.left", invoke("check", provider, reject=True))

    wrapper = tmp / "caller.lorlib"
    use = """use "append.lorlib";
proc send(array old, array log, array events)
    returns (array old, (array | array) log, array events)
    ensures log.left when events.length <= 2048 && log.spare >= events.length
    ensures log.left.contents == log.contents ++ events.contents {
  call appendAll(log, events);
}
"""
    provider.write_text(original)
    for test in ("log.spare >= events.length", "events.length <= log.spare",
                 "log.spare >= events.length + 2"):
        wrapper.write_text(use.replace("log.spare >= events.length", test))
        invoke("check", wrapper)
    for test in ("log.spare >= old.length", "old.spare >= events.length",
                 "log.spare >= events.length - 1", "log.spare <= events.length"):
        wrapper.write_text(use.replace("log.spare >= events.length", test))
        expect("cannot prove ensures log.left", invoke("check", wrapper, reject=True))
    wrapper.write_text(use)
    provider.write_text(weak.read_text())
    expect("cannot prove ensures log.left", invoke("check", wrapper, reject=True))

    # The same lower-bound transfer applies to a direct word-sized request.
    wrapper.write_text("""proc issueWords(array out, word count) returns ((pending | array) out)
        ensures out.left when out.spare >= count && count <= 4096 {
      issue out count upto 4096;
    }""")
    invoke("check", wrapper)
    wrapper.write_text(wrapper.read_text().replace(">= count", ">= count - 1"))
    invoke("check", wrapper, reject=True)


def composition(tmp):
    provider = tmp / "append.lorlib"
    provider.write_text(APPEND.read_text())
    path = tmp / "collect.lorlib"
    path.write_text(COLLECT)
    expect("out.contents ++ b.items ++ a.items ++ [marker,255]", invoke("interface", path))
    client = tmp / "replay.lorlib"
    client.write_text(REPLAY)
    invoke("check", client)
    # An unknown source can add words. A literal contributes exactly its words.
    for old, new in [(">= x.length", "<= x.length"), ("a.count + 2", "a.count + 3"),
                     ("out.length + 2", "out.length + 1"), ("[7,8]", "[8,7]")]:
        client.write_text(REPLAY.replace(old, new))
        expect("cannot prove ensures", invoke("check", client, reject=True))

    other = tmp / "other.lorlib"
    # Different aliases for the same path still have distinct public names.
    other.write_text(COLLECT.replace("++ a.items", "++ a.values"))
    invoke("check", other)
    expect("does not preserve ensures out.left.left.contents",
           invoke("check", other, "--against", path, reject=True))
    # A reader returned by the first call can appear twice, in order.
    twice = COLLECT.replace("appendAll(out, a)", "appendAll(out, b)")
    other.write_text(twice.replace("++ a.items", "++ b.items"))
    invoke("check", other)
    for old, new in [("b.items ++ a.items", "a.items ++ b.items"),
                     ("b.items ++ a.items", "b.items ++ b.items"),
                     ("[marker,0xff]", "[255,marker]"),
                     ("call appendAll(out, a)", "push out 0; call appendAll(out, a)"),
                     ("out.left.right.contents", "out.right.contents")]:
        other.write_text(COLLECT.replace(old, new))
        expect("cannot prove ensures out.", invoke("check", other, reject=True))

    # The unchanged private body cannot justify an unpublished promise.
    provider.write_text(APPEND.read_text().replace(PROMISE, ""))
    expect("cannot prove ensures out.left.right.contents", invoke("check", path, reject=True))


def syntax(tmp):
    # Use an absent exit to test parsing independently of the copy recognizer.
    path = tmp / "limits.lorlib"

    def check(rhs, reject=False):
        path.write_text("proc many(array out, word k) returns ((array | array) out) "
                        f"ensures out.left.contents == {rhs} {{ right out array; }}")
        return invoke("interface", path, reject=reject)

    inputs = " ++ ".join(["out.contents"] * 64)
    words = ",".join(["k"] * 64)
    full = f"{inputs} ++ [{words}]"
    expect(full, check(full))
    assert check("out.contents ++ []") == check("out.contents")
    expect("more than 64 input sequences", check(inputs + " ++ out.contents", True))
    expect("more than 64 words", check(f"out.contents ++ [{words},1]", True))
    for tail, error in [("out.length", "expected a sequence"), ("k", "expected an input sequence"),
                        ("[k] ++ out.contents", "suffix must come last"),
                        ("[out]", "expected a word input"), ("0", "expected '['"),
                        ("out.contents - 1", "arithmetic is unavailable on sequences")]:
        expect(error, check("out.contents ++ " + tail, True))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lorenz", type=Path, default=ROOT / ".lake/build/bin/lorenz")
    source.CLI = parser.parse_args().lorenz.resolve()
    with TemporaryDirectory() as folder:
        provider(Path(folder))
        progress(Path(folder))
        composition(Path(folder))
        syntax(Path(folder))
    print("Checked exact owner contents, ordered substitution, limits and replacements")
