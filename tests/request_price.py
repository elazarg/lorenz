"""Price the reservation a caller can reach while preserving both refusal paths."""
from pathlib import Path
from tempfile import TemporaryDirectory

from source import ROOT, expect, invoke, quote


COPY = """stream copyAll(mut array dst, array src)
    budget steps 3*len(src)+1 width len(src) {
  for x in src { emit dst x; }
}
"""
APPEND = """export appendAll;
""" + COPY + """proc appendAll(array dst, array src, saved ok) {
  call copyAll(dst,src) upto LIMIT { set ok = 1; } else { set ok = 0; }
}
"""
POOL = """pool {
  array dst; push dst 17;
  array src; push src 7; push src 42;
  word ok = 0;
  call appendAll(dst,src,ok);
  drop src; drop ok; publish dst;
}
"""


def write(root, name, body):
    path = root / name
    path.write_text(body)
    return path


def append(tmp):
    def client(name, cap):
        text = APPEND.replace(" upto LIMIT", "" if cap is None else f" upto {cap}")
        lib = write(tmp, name + ".lorlib", text)
        path = write(tmp, name + ".lor", f'use "{lib.name}";\n' + POOL)
        return path, lib

    wide, lib = client("wide", 4096)
    tight, other = client("tight", 2)
    variable, _ = client("variable", None)
    # For every split of at most two input words between dst and src,
    # the two linked procedures have the same reachable widths. Their
    # public contracts still cover different limits on larger inputs.
    for size in (0, 2):
        public, linked = invoke("price", lib, "appendAll", size).splitlines()
        capped, local = invoke("price", other, "appendAll", size).splitlines()
        assert public != capped and linked == local
    quote(wide, 40, 12, 2)
    assert invoke("check", wide) == invoke("check", tight)
    assert invoke("explore", wide, 0) == invoke("explore", tight, 0)
    expect("steps<=36912 cells<=12300 frames<=2", invoke("portable", wide))
    expect("steps<=75 cells<=21 frames<=2", invoke("portable", variable))
    assert invoke("explore", wide, 0) == invoke("explore", variable, 0)
    expect("steps<=40 cells<=12", invoke("relink", wide, lib, other))
    short = invoke("trace", wide, 40, 8, 2)
    expect("reserve 2 -> refused (short by 1)", short)
    expect("publish length=1 capacity=1 words=[17]", short)
    full = invoke("trace", wide, 40, 9, 2)
    expect("publish length=3 capacity=3 words=[17,7,42]", full)
    expect("grant=40 work=40 cells=9 frames=2", full)

    # A later client may supply a larger input. Shrinking the provider
    # by hand would turn its successful append into an oversized request.
    for path in (wide, tight, variable):
        path.write_text(path.read_text().replace("push src 42;", "push src 42; push src 99;"))
    expect("words=[17,7,42,99]", invoke("trace", wide, 1000, 40, 2))
    assert invoke("trace", wide, 1000, 40, 2) == invoke("trace", variable, 1000, 40, 2)
    refused = invoke("trace", tight, 1000, 40, 2)
    expect("publish length=1 capacity=1 words=[17]", refused)
    assert "reserve " not in refused


def controls(tmp, body, ceiling, price=None):
    wide = write(tmp, "large.lor", body.replace("LIMIT", "4096"))
    tight = write(tmp, "small.lor", body.replace("LIMIT", str(ceiling)))
    for mode in ("check", "portable"):
        assert invoke(mode, wide) == invoke(mode, tight), body
    if price is not None:
        quote(wide, *price)
    assert invoke("explore", wide, 0) == invoke("explore", tight, 0), body
    return wide


def streams(tmp):
    write(tmp, "framing.lorlib", (ROOT / "lib/framing.lorlib").read_text())
    frame = """use "framing.lorlib";
pool {
  array out; array src;
  call stuffFrame(out,src) upto LIMIT {} else {}
  drop src; publish out;
}
"""
    expect("words=[0,1]", invoke("trace", controls(tmp, frame, 2, (27, 6, 1)), 27, 6, 1))
    tiny = write(tmp, "tiny.lor", frame.replace("LIMIT", "1"))
    assert "reserve " not in invoke("trace", tiny, 27, 6, 1)

    # Price the full scratch peak even when finish discards everything.
    checkpoint = """stream echo(mut array dst, array input)
    budget steps 8*len(input)+1 width 2*len(input) {
  for x in input { emit dst x; emit dst x; finish dst 0; }
}
pool {
  array out; array src; push src 11; push src 14;
  call echo(out,src) upto LIMIT {} else { push out 99; }
  drop src; publish out;
}
"""
    path = controls(tmp, checkpoint, 4, (55, 13, 1))
    expect("reserve 0 -> ready", invoke("trace", path, 55, 5, 1))

    # A seven-word table is only probed. The two keys bound both passes
    # and the reservation, even though the longest reader is larger.
    indexed = """stream get(mut array dst, array table, array indexes)
    budget steps 12*len(indexes)+3 width len(indexes) {
  for i in indexes {
    if index x = i in table { emit dst x; } else { emit dst 0; }
  }
}
pool {
  array out; array vals; array keys;
  push vals 11; push vals 12; push vals 13; push vals 14; push vals 15; push vals 16; push vals 17;
  push keys 0; push keys 6;
  call get(out,vals,keys) upto LIMIT {} else {}
  drop vals; drop keys; publish out;
}
"""
    path = controls(tmp, indexed, 2, (107, 30, 1))
    expect("words=[11,17]", invoke("trace", path, 107, 30, 1))

    repeated = """stream duplicate(mut array dst, array x, array y)
    budget steps 3*len(x)+3*len(y)+2 width len(x)+len(y) {
  for v in x { emit dst v; }
  for v in y { emit dst v; }
}
pool {
  array out; array src; push src 1; push src 9;
  call duplicate(out,src,src) upto LIMIT {} else {}
  drop src; publish out;
}
"""
    path = controls(tmp, repeated, 4)
    expect("words=[1,9,1,9]", invoke("trace", path, 1000, 40, 2))


def dynamic(tmp):
    for n in (0, 2, 4):
        for effect in ("reserve dst n upto LIMIT { fill dst 7; } else {}",
                       "reserve dst n upto LIMIT { cancel dst; } else {}",
                       "issue dst n upto LIMIT; match dst { left { fill dst 7; } right {} }"):
            body = f"pool {{ array dst; push dst 17; word n = {n}; {effect} drop n; publish dst; }}"
            path = controls(tmp, body, n)
            if n == 2 and "cancel" in effect:
                expect("length=1 capacity=3 words=[17]", invoke("trace", path, 14, 9, 0))
    branch = """pool {
  array out; array gate; word n = 0;
  reserve gate 24 { cancel gate; set n = 1; } else { set n = 4; }
  reserve out n upto LIMIT { fill out 78; } else { push out 99; }
  drop n; drop gate; publish out;
}
"""
    controls(tmp, branch, 4)
    for n in (2, 4294967295):
        path = write(tmp, "refuse.lor", f"""pool {{
  array out; word n = {n};
  reserve out n upto 1 {{ fill out 5; }} else {{ push out 9; }}
  drop n; publish out;
}}
""")
        text = invoke("trace", path, 100, 100, 1)
        expect("words=[9]", text)
        assert "reserve " not in text


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        root = Path(folder)
        append(root)
        streams(root)
        dynamic(root)
    print("Checked bounded requests, reader prices, refusal and retained capacity")
