"""Regression cases for bounded price checks, source grammar and kernel replacement."""

from tempfile import TemporaryDirectory
from pathlib import Path

from source import expect, invoke


def ceilings(path):
    # Even this small expression exceeds the comparison budget. Avoid
    # relying on a particular time or memory threshold for the test.
    price = "(n+bits(n)+1)"
    forms = [
        "fn f(mut array a) steps at_most %s + 8 { for x in a { set x = x + 1; } }",
        "proc f(array a) budget steps s + %s + 8 cells 2*s + 0 frames 1 growth 0 {}",
    ]
    for _ in range(3):
        price = f"({price}*{price})"
    for form in forms:
        path.write_text(form % price)
        invoke("check", path)
        path.write_text(form % f"({price}*{price})")
        expect("polynomial comparison work limit", invoke("check", path, reject=True))


def syntax(path):
    for header in ["a", "reverse a", "0 .. len(a)", "reverse 1 .. len(a)", "1 a"]:
        path.write_text(f"fn f(mut array a) {{ for x in {header} {{}} }}")
        invoke("check", path, reject=header == "1 a")


def addresses(path):
    # The continuation can reuse a successful branch's temporary name.
    # Exercise it through a nested prefix call and a grouped reader.
    path.write_text("""fn swapPairs(mut array a, array r) {
  for i in 0 .. len(a) / 2 {
    let v = 0;
    if index j = i in r { load r[j] into v; } else { break; }
    if index j = i in a { store a[2*i+1] v; }
    swap a[2*i] a[2*i+1];
  }
}
fn edit(mut array a, array r) {
  if index k = 2 in a { call swapPairs(a[0 .. k], r); }
}
pool {
  array a; push a 11; push a 22; push a 33;
  array r; push r 42;
  call edit(a, r);
  drop r; drop a;
}
""")
    expect("[42,11,33]", invoke("trace", path, 10000, 256, 5))
    for bad in [
        "let i = 10; store a[i] 0;",
        "if index i = 0 in r { store a[i] 0; }",
        "if index i = 0 in a { set i = 7; store a[i] 0; }",
        "for i in 0 .. len(a) / 2 { swap a[2*i] a[2*i+2]; }",
        "if index i = 0 in a {} store a[i] 0;",
    ]:
        path.write_text(f"fn edit(mut array a, array r) {{ {bad} }}")
        invoke("check", path, reject=True)


def replacement(root):
    kernels = {}
    for more in [False, True]:
        for swap in [False, True]:
            before = "set x = x + 1;" if more else ""
            arms = ["set x = 7;", "for v in a { set v = x; }"]
            if swap:
                arms.reverse()
            path = root / f"k_{int(more)}_{int(swap)}.lorlib"
            path.write_text(f"""export k;
fn k(mut array a, word w) steps infer {{
  let x = w;
  {before}
  if x {{ {arms[0]} }} else {{ {arms[1]} }}
}}
""")
            kernels[more, swap] = path
    for (candidate, _), new in kernels.items():
        for (baseline, _), old in kernels.items():
            fail = candidate and not baseline
            reply = invoke("check", new, "--against", old, reject=fail)
            expect("price unproved" if fail else "checked signatures", reply)


def read_only(root):
    search = root / "search.lorlib"
    old = root / "mutable.lorlib"
    altered = root / "changed.lorlib"
    client = root / "client.lor"
    search.write_text(Path("lib/search.lorlib").read_text())
    old.write_text(search.read_text().replace("(array sorted_words", "(mut array sorted_words"))
    expect("fn bisect_left(array sorted_words,", invoke("interface", search))
    # A cheaper implementation can change all the words when its old
    # contract allows writes. An inspection contract must exclude it.
    clause = """  let position = 0;
  partition item in sorted_words while item < key into position;
  return position;"""
    assert old.read_text().count(clause) == 1
    altered.write_text(old.read_text().replace(clause, """  if index i = 0 in sorted_words {
    store sorted_words[i] 0;
  }
  return 0;"""))
    invoke("check", altered, "--against", old)
    invoke("check", search, "--against", old)
    for candidate in (altered, old):
        expect("requires a read-only target", invoke("check", candidate, "--against", search, reject=True))

    client.write_text("""use "search.lorlib";
pool steps 236 cells 11 frames 1 publishes ([7,11,17]) {
  array a; push a 7; push a 11; push a 17;
  word x = 0;
  repeat 12 { call bisect_left(a, 10) into x; }
  drop x; publish a;
}""")
    expect("portable header proved published=[[7,11,17]]", invoke("portable", client, "--header"))
    expect("requires a read-only target", invoke("relink", client, search, altered, reject=True))
    source = client.read_text()
    client.write_text(source.replace("search.lorlib", "mutable.lorlib"))
    expect("cannot prove published=", invoke("portable", client, "--header", reject=True))
    client.write_text(source.replace("search.lorlib", "changed.lorlib"))
    expect("words=[0,11,17]", invoke("trace", client, 236, 11, 1))

    # A price and a read-only contract do not constrain the scalar result.
    altered.write_text(search.read_text().replace(clause, "  return 0;"))
    client.write_text(source)
    invoke("relink", client, search, altered)
    wrapper = """use "search.lorlib";
proc lookup(array xs, saved pos, word key)
    ensures xs.contents == xs.contents {
  call bisect_left(xs, key) into pos;
}"""
    client.write_text(wrapper)
    invoke("check", client)
    client.write_text(wrapper.replace("search.lorlib", "mutable.lorlib"))
    expect("cannot prove ensures xs.contents", invoke("check", client, reject=True))


def read_views(root):
    client = root / "views.lor"
    src = """fn tailSum(array xs) returns word steps infer {
  let result = 0;
  for x in reverse xs limit 2 { set result = result + x; }
  return result;
}
fn countBoth(array xs, array ys) returns word steps infer {
  return len(xs) * 10 + len(ys);
}
fn twice(array xs) returns word steps infer {
  let result = 0;
  call countBoth(xs, xs) into result;
  return result;
}
fn firstTwo(array xs) returns word steps infer {
  let result = 0;
  if index end = 2 in xs { call twice(xs[0 .. end]) into result; }
  return result;
}
pool {
  array a; push a 7; push a 11; push a 17;
  array b; word x = 0;
  call firstTwo(a) into x; push b x;
  call tailSum(a) into x; push b x;
  call countBoth(a, a) into x; push b x;
  drop x; publish b; publish a;
}"""
    client.write_text(src)
    # An alias in a nested subloan sees just its caller's two words.
    invoke("verify", client, 78, 13, 1, "--published", "22,28,33", "7,11,17")
    # Mutable and read-only scans use the same visit price.
    for declaration in ["array", "mut array"]:
        client.write_text(src.replace("tailSum(array", f"tailSum({declaration}"))
        expect("grant=78 work=78", invoke("trace", client, 78, 13, 1))

    for op in ["store a[i] 0;", "swap a[i] a[i];", "if 0 { store a[i] 0; }"]:
        client.write_text(f"fn edit(array a) {{ if index i = 0 in a {{ {op} }} }}")
        expect("cannot write", invoke("check", client, reject=True))
    client.write_text("fn edit(array a) { for x in a { set x = 1; } }")
    expect("not a mutable word", invoke("check", client, reject=True))
    for target in ["a", "a[0 .. i]"]:
        client.write_text("fn edit(mut array a) {}\n"
                          f"fn inspect(array a) {{ if index i = 1 in a {{ call edit({target}); }} }}")
        expect("read-only loan", invoke("check", client, reject=True))
    for call in ["fn caller(mut array a) { call both(a, a); }",
                 "pool { array a; call both(a, a); drop a; }"]:
        client.write_text("fn both(mut array a, array b) {}\n" + call)
        expect("alias", invoke("check", client, reject=True))


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        ceilings(root / "price.lor")
        syntax(root / "syntax.lor")
        addresses(root / "addresses.lor")
        replacement(root)
        read_only(root)
        read_views(root)
    print("Checked loan bounds, traversal, addresses, read-only effects and reader aliases")
