"""Check word tests and the scope, nesting cost and price of else-if."""

from pathlib import Path
from tempfile import TemporaryDirectory

from source import expect, invoke


def branches(path, header, limit, value, tail):
    def write(body):
        path.write_text(f"{header} {{\n{body}\n{tail}\n}}\n")

    indexed = "array" in header
    first = "index i = 8 in a" if indexed else "x == 8"
    second = "index i = x in a" if indexed else "x == 0"
    # Both successful arms can use the same local name.
    prefix = f"if {first} {{ {value} }} else "
    nested = f"if {second} {{ {value} }} else {{}}"
    write(prefix + nested)
    price = invoke("price", path, "f", 3)
    write(prefix + "{ " + nested + " }")
    assert invoke("price", path, "f", 3) == price

    if indexed:
        for body in [prefix + "if i {}", prefix + nested + " if i {}"]:
            write(body)
            expect("unknown word 'i'", invoke("check", path, reject=True))

    # A comparison spans lines so the error must identify the operator itself.
    for op, bit in [("&&", "&"), ("||", "|")]:
        write(f"if (x > 0\n    {op}\n    x < 8) {{}}")
        error = invoke("check", path, reject=True)
        expect(f":3: unsupported '{op}' in word expressions", error)
        expect(f"Bitwise '{bit}' evaluates both tests", error)
        expect(f"(x != 0) {bit} (y != 0)", error)
        expect("'if' statements to short-circuit", error)
        write(f"if (x > 0) {bit} (x < 8) {{}} // && and ||")
        invoke("check", path)

    write("if x {}\nelse if x {}\nelse if missing\n{}")
    expect(":4: unknown word 'missing'", invoke("check", path, reject=True))
    write(" else ".join(["if x {}"] * limit))
    invoke("check", path)
    write(" else ".join(["if x {}"] * (limit + 1)))
    expect("nested too deeply", invoke("check", path, reject=True))


def pools(path):
    # A deferred arm is exactly one conditional, even if it contains nested blocks.
    def pool(body):
        path.write_text(f"""pool {{
  array a;
  push a 6;
  array b;
  {body}
  push b 9;
  drop a;
  drop b;
}}
""")

    actions = ("check", "run", "portable")

    def observe(body):
        pool(body)
        return [invoke(action, path, 500, 80, 2) for action in actions]

    first = "if read x = a[5] { push b x; } else "
    second = "if read x = a[0] { if x { push b x; } else { push b 8; } }"
    last = "if 1 { push b 2; } else { push b 4; }"
    assert observe(first + second + " else " + last) == observe(
        first + "{ " + second + " else { " + last + " } }")
    assert observe("if 0 {} else if 0 { drop a; array a; }") == observe(
        "if 0 {} else { if 0 { drop a; array a; } }")
    pool(first + "if x {}")
    expect("unknown", invoke("check", path, reject=True))
    pool(first + "if 1 {\n    push b missing;\n  }")
    expect(":6:", invoke("check", path, reject=True))
    pool("if 0 {} else if 1 { drop a; }")
    invoke("check", path, reject=True)
    pool("if 1 {} else if 0")
    invoke("check", path, reject=True)


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        pools(Path(tmp) / "choose.lor")
        source = Path(tmp) / "choose.lorlib"
        branches(source, "fn f(word x) returns word steps infer", 63, "return x;", "return 3;")
        branches(source, "fn f(array a, word x) returns word", 31, "return i;", "return 3;")
        branches(source, "stream f(mut array dst, array a, word x) steps infer",
                 15, "emit dst i;", "emit dst 3;")
