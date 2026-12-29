"""Check Lorenz's file-local, metered compile-time word interpreter."""

from tempfile import TemporaryDirectory
from pathlib import Path

from source import expect, invoke

EXAMPLE = Path("examples/compiler/staged.lorlib")


def specialization(root):
    plain = root / "plain.lorlib"
    plain.write_text("""
fn lane(word tile) returns word steps at_most 4
    ensures result <= 127 ensures result == (tile & 127) {
  return tile & 127;
}
""")
    assert invoke("comptime", EXAMPLE).splitlines() == [
        "@tile=128 steps=75", "@mask=127 steps=3",
        "assert passed steps=3", "assert passed steps=5",
        "comptime steps=86 limit=65536",
    ]
    assert invoke("comptime", plain) == "comptime steps=0 limit=65536"
    for cmd in [("price", ["lane", 0]), ("interface", []), ("target", ["--word", "lane"])]:
        name, args = cmd
        assert invoke(name, EXAMPLE, *args) == invoke(name, plain, *args)
    invoke("check", EXAMPLE, "--against", plain)
    invoke("check", plain, "--against", EXAMPLE)
    for src, out in [(EXAMPLE, "staged"), (plain, "direct")]:
        invoke("compile", src, root / out, "--word", "lane")
    assert (root / "staged").read_bytes() == (root / "direct").read_bytes()
    invoke("certify", EXAMPLE, root / "direct", "--word", "lane")


def meter(path):
    # Two calls use the whole file allowance. The next step must fail.
    src = """
fn half() returns word steps infer { repeat 32764 {} return 9; }
comptime a = half();
comptime b = half();
"""
    path.write_text(src)
    assert invoke("comptime", path).splitlines() == [
        "@a=9 steps=32768", "@b=9 steps=32768", "comptime steps=65536 limit=65536",
    ]
    for extra in ["comptime c = 0;", "comptime assert 1;"]:
        path.write_text(src + extra)
        expect("inconclusive: comptime work exceeds 65536", invoke("check", path, reject=True))
    spin = """
fn spin(word x) returns word steps infer {
  repeat 1000000000 { if x { break; } }
  return x;
}
"""
    path.write_text(spin + "comptime early = spin(17);")
    expect("@early=17 steps=", invoke("comptime", path))
    for call in ["spin(0)", "spin(spin(0))", "select(1, 7, spin(0))"]:
        path.write_text(spin + f"comptime late = {call};")
        expect("comptime work exceeds", invoke("comptime", path, reject=True))


def syntax(path):
    # A generated ten-digit unsigned value has the same interpretation as
    # a word, a decimal repeat count and a resource amount.
    path.write_text("""
comptime full = ~0;
comptime zero = @full + 1;
fn echo(word x) returns word steps at_most @full {
  repeat @full { break; }
  return x;
}
pool steps @full cells 2 frames @zero delivers ([@full]) {
  array out;
  push out echo(@full);
  drop out;
}
""")
    expect("@full=4294967295", invoke("comptime", path))
    expect("drops=[[4294967295]]", invoke("check", path))

    # Repeated use costs a literal each time. Names are hygienic, and only
    # an explicit @ reference changes a token.
    path.write_text("""
comptime x = (0xffffffff + 3);
comptime assert (7 / 0) == 0;
comptime assert (7 % 0) == 7;
comptime assert (1 << 32) == 0;
comptime steps = @x * 5 + 6;
fn increment(word x) returns word steps at_most @steps {
  let y = x;
  repeat @x { set y = y + 1; }
  return y;
}
comptime result = increment(@x);  // @result @missing
pool steps @steps cells @x frames 0 delivers ([@result]) {
  array out;
  push out @result;
  drop out;
}
""")
    expect("@x=2 steps=3", invoke("comptime", path))
    expect("word increment steps=16", invoke("price", path, "increment", 0))
    expect("drops=[[4]]", invoke("check", path))
    expect("words=[4]", invoke("trace", path))
    path.write_text("""
comptime amount = 3;
comptime draw = @amount / 2;
pool steps 6 cells 2 frames 0 spends (Calls = @draw)
  with (quota(Calls) budget = @amount) {
  if split budget @draw as fee { spend fee; } else {}
}
""")
    expect("quota Calls return 2", invoke("trace", path, "--allow", "Calls=3"))
    expect("requests 3", invoke("check", path, "--allow", "Calls=2", reject=True))
    for body, msg in [
        ("comptime x = 1; comptime x = 2;", "duplicate comptime name 'x'"),
        ("comptime x = runtime;", "unknown word 'runtime'"),
        ("comptime x = len(a);", "unknown word 'len(a)'"),
        ("comptime x = @later; comptime later = 1;", "@later"),
        ("comptime x = @x;", "@x"),
        ("comptime x = late(); fn late() returns word steps infer {return 1;}",
         "unknown word function 'late'"),
        ("comptime assert 0;", "comptime assertion failed"),
        ("comptime n = @ 3;", "expected a comptime name"),
        ("comptime n = 1; fn @n() returns word steps infer { return 0; }", "expected a name"),
        ("comptime n = 1; fn f() returns word steps at_most @n {return 1;}", "above 1"),
        ("export n; comptime n = 1;", "unknown export 'n'"),
    ]:
        path.write_text(body)
        expect(msg, invoke("check", path, reject=True))
    path.write_bytes(b"comptime x = 1;\r\n// @x\r\ncomptime assert @x == 2;\r\n")
    expect(path.name + ":3: comptime assertion failed", invoke("check", path, reject=True))


def modules(root):
    old = root / "@result.lorlib"
    new = root / "replacement.lorlib"
    src = root / "client.lor"
    provider = """
comptime local = 11;
fn tag() returns word steps infer { return @local; }
"""
    old.write_text(provider)
    src.write_text('use "@result.lorlib"; comptime x = @local;')
    expect("@local", invoke("check", src, reject=True))
    src.write_text("""
use "@result.lorlib";
comptime result = tag();
pool steps 10 cells 2 frames 0 delivers ([@result]) {
  array out;
  push out @result;
  drop out;
}
""")
    expect("drops=[[11]]", invoke("check", src))
    assert invoke("comptime", src).splitlines()[0] == "@result=11 steps=2"
    new.write_text(provider)
    invoke("relink", src, old, new)
    new.write_text(provider.replace("11", "12"))
    invoke("check", new, "--against", old)
    expect("relink changed the client pool source", invoke("relink", src, old, new, reject=True))

    # A replacement must not change a staged plugin limit either.
    src.write_text("""
use "@result.lorlib";
comptime result = tag();
stream pass(mut array dst, array input) returns word steps infer {
  for x in input { emit dst x; }
  return 1;
}
plugin pass upto @result publish with quota(Calls);
""")
    expect("input<=11", invoke("check", src))
    for command in [("relink", src, old, new), ("target", src, "--replace", old, new)]:
        expect("relink changed the client plugin source", invoke(*command, reject=True))
    new.write_text(provider)
    expect("identical admission gates", invoke("relink", src, old, new))


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        root = Path(directory)
        specialization(root)
        meter(root / "meter.lorlib")
        syntax(root / "test.lor")
        modules(root)
    print("Checked staged values, aggregate interpreter work, generated literals and relinking")
