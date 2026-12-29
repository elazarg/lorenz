"""Integration regressions for sweeps, diagnostics and imported procedure prices."""

from pathlib import Path
import re
from tempfile import TemporaryDirectory

from source import ROOT, expect, invoke


def ladder(high, large):
    indices = range(high, high - 9, -1)
    rows = ["pool steps 40000 cells 8202 frames 0 {" if large else
            "pool steps 2000 cells 9 frames 0 {"]
    if large:
        rows.append("array big; repeat 4000 { push big 1; }")
    rows.extend(f"array a{i};" for i in indices)
    rows.extend(f"reserve a{i} {1 << i} {{ fill a{i} {i}; }} else {{}}" for i in indices)
    rows.extend(f"drop a{i};" for i in indices)
    return "\n".join(rows + ["drop big; }" if large else "}"])


def bounds(p):
    # Charging ticks requires no proportional amount of host work.
    p.write_text("fn main() { tick 300000000; }")
    expect("grant=300000000", invoke("run", p, 300000000, 0, 0))
    # Loan arguments do require host work, and must be prepaid.
    p.write_text("""fn spin(word x) returns word steps infer {
        let y = x; repeat 300000000 { set y = y + 1; } return y;
    }
    fn k(mut array a, word n) steps infer { for x in a { set x = n; } }
    pool steps 10 cells 4 frames 1 { array a; call k(a, spin(1)); drop a; }""")
    expect("word evaluation exceeds", invoke("check", p, reject=True))
    expect("inconclusive", invoke("funding", p, 4, reject=True))
    p.write_text(ladder(12, True))
    expect("stable_from=12282", invoke("check", p))
    p.write_text(ladder(8, False))
    expect("stable_from=520", invoke("check", p))
    p.write_text("""pool { array a; repeat 600 { push a 1; }
       array b; reserve b 1 { fill b 2; } else {} drop a; drop b; }""")
    expect("cells=1537 ", invoke("require", p, 100000, 5))
    expect("cells=1537..inf", invoke("explore", p, 0))
    p.write_text("pool steps 4 cells 3 frames 0 { array a; push a 1; drop a; }")
    expect("need 5 steps, only 4", invoke("check", p, reject=True))
    expect("minimum draw=5", invoke("funding", p))
    expect("draw=5", invoke("explore", p, 3))
    expect("grant=5", invoke("trace", p, 5, 3, 0))
    expect("verified", invoke("verify", p, 5, 3, 0))
    invoke("run", p, reject=True)


def gates(p):
    # The refusal arm would later exhaust the draw. Its first push already
    # lacks storage. With one more cell we cancel and skip both pushes.
    p.write_text("""pool {
        array a;
        reserve a 1 { cancel a; } else { push a 1; push a 2; }
        drop a;
    }""")
    for command in ("run", "trace", "verify", "funding"):
        budget = (1,) if command == "funding" else (7, 1, 0)
        denied = invoke(command, p, *budget, reject=True)
        expect("need 1 cell, only 0 available", denied)
        expect("need 2 cells, only 1 available", denied)
        assert "steps" not in denied and "need 4 cells" not in denied, denied
    expect("cells=0..1 need 2 cells", invoke("explore", p, 0))
    expect("minimum cells=2", invoke("require", p, 5, 0))
    expect("grant=5", invoke("run", p, 5, 2, 0))

    # Even the denied prefix can cost more than the next funded path.
    p.write_text("""pool {
        array a; push a 1; push a 2; array b;
        reserve b 1 { cancel b; } else { push a 3; }
        drop b; drop a;
    }""")
    expect("need 4 cells, only 0 available", invoke("funding", p, 4, reject=True))
    expect("cells=0..4 need 5 cells", invoke("explore", p, 0))
    expect("minimum draw=14", invoke("funding", p, 5))

    # A paid first probe can still have a denied successor. The sweep
    # must report the first failing size after replaying its cached prefix.
    p.write_text("""pool {
        array a;
        reserve a 3 { cancel a; word ok=1; } else { word ok=0; }
        push a ok; drop ok; drop a;
    }""")
    invoke("run", p, 11, 3, 0)
    denied = invoke("verify", p, 11, 3, 0, reject=True)
    expect("at 4 cells", denied)
    expect("need 1 cell, only 0 available", denied)
    expect("cells=4..4 need 5 cells", invoke("explore", p, 3))
    invoke("verify", p, 10, 5, 0)

    # A rejected gate must prevent an expensive suffix from consuming
    # checker work. The same suffix is inconclusive once the gate is paid.
    slow = """fn slow(word x) returns word steps infer {
        repeat 300000 {} return x;
    }
    """
    for source, cells, why in [
        ("pool { array a; push a slow(1); drop a; }", 0, "1 cell"),
        ("proc f() { word y = slow(1); drop y; } pool { call f(); }", 2, "1 frame"),
        ("""pool with (quota(Calls) q = 1) {
            if split q 1 as part { spend part; word y = slow(1); drop y; } else {}
        }""", 1, "1 cell"),
    ]:
        p.write_text(slow + source)
        for command in ("run", "trace", "verify"):
            denied = invoke(command, p, 500000, cells, 0, reject=True)
            expect(f"need {why}, only 0 available", denied)
            assert "inconclusive" not in denied, denied
        if why == "1 cell":
            expect("need 1 cell", invoke("funding", p, cells, reject=True))
        expect("inconclusive", invoke("run", p, 500000, 2, 1, reject=True))
        short = invoke("run", p, 20, 2, 1, reject=True)
        expect("word evaluation exceeds", short)
        assert "inconclusive" not in short, short


def diagnostics(p):
    p.write_text("proc mk() returns (word array out) { array out; push out 5; }")
    invoke("check", p, reject=True)
    p.write_text("pool {\n  array a;\n  repeat 2 {\n    drop typo;\n  }\n  drop a;\n}")
    message = invoke("check", p, reject=True)
    expect(f"{p}:4:", message)
    if message.count(p.name) != 1:
        raise AssertionError(message)
    p.write_text("fn a(word x) returns word steps infer { return missing; }\n"
                 "fn b(word y) returns word steps infer { return other; }")
    errors = invoke("check", p, reject=True)
    expect(f"{p.name}:1:", errors)
    expect(f"{p.name}:2:", errors)
    for start, action in [
        ("fn f(word x) returns word steps infer", "return missing;"),
        ("fn f(mut array a) steps infer", "set missing = 1;"),
        ("stream f(mut array dst, array src) steps infer", "emit dst missing;"),
    ]:
        p.write_text(start + " {\n" + "// filler\n" * 5 + action + "\n}")
        expect(f"{p}:7:", invoke("check", p, reject=True))
    p.write_text("pool { }")
    bad = invoke("run", p, reject=True)
    expect("lorenz run FILE", bad)
    if len(bad.splitlines()) > 1:
        raise AssertionError(bad)


def linked(folder, client):
    # Extra exports may collide in the importing module even at a lower price.
    base = folder / "base.lorlib"
    mid = folder / "mid.lorlib"
    new = folder / "new.lorlib"
    base.write_text("fn bump(word x) returns word steps infer { return x + 1; }")
    mid.write_text('use "base.lorlib"; export twice;\n'
                   'fn twice(word x) returns word steps infer { return bump(bump(x)); }')
    client.write_text('use "mid.lorlib"; pool steps 100 cells 2 frames 1 delivers ([3]) '
                      '{ array a; push a twice(1); drop a; }')
    new.write_text(base.read_text() + "\nfn twice(word x) returns word steps infer { return 0; }")
    invoke("check", client)
    invoke("check", new, "--against", base)
    expect("duplicate function 'twice'", invoke("relink", client, base, new, reject=True))
    base.write_text(new.read_text())
    expect("duplicate function 'twice'", invoke("check", client, reject=True))

    # Upper bounds alone cannot promise a lower price on a particular path.
    ref = folder / "buffered.lorlib"
    ref.write_text("""export appendSamples;
    proc appendSamples(array log, word count, word sample) returns ((array | array) log) {
      reserve log count upto 4 { fill log sample; set count = 1; }
      else { set count = (count + 1 + 1 + 1 + 1 + 1 + 1) * 0; }
      if count { left log array; } else { right log array; }
    }""")
    new.write_text(ref.read_text().replace("count = 1;", "count = ((count + 1) * 0) + 1;")
                   .replace("(count + 1 + 1 + 1 + 1 + 1 + 1) * 0", "0"))
    log = ROOT / "examples/log"
    (folder / "submit.lorlib").write_text((log / "submit.lorlib").read_text())
    client.write_text((log / "client.lor").read_text().replace("steps 34", "steps 31"))
    invoke("check", client)
    expect("checked by relink", invoke("check", new, "--against", ref))
    # The first unfunded gate costs one step. The full price is checked
    # separately after installing the replacement.
    denied = invoke("relink", client, ref, new, reject=True)
    expect("need 1 step, only 0 available", denied)
    expect("need 32 steps, only 31 available", denied)
    # A portable quote accounts for either success price through submit.
    error = invoke("portable", client, reject=True)
    expect("portable estimate exceeds step limit 31", error)
    price = re.search(r"steps<=(\d+) cells<=(\d+) frames<=(\d+)", error)
    assert price and int(price[1]) >= 37
    limits = price.groups()
    invoke("portable", client, *limits)
    ref.write_text(new.read_text())
    expect("minimum draw=37", invoke("funding", client, 10))
    invoke("portable", client, *limits)
    invoke("run", client, *limits)


def shared(p):
    lib = "proc f0(array a, word n) { reserve a n upto 4 { fill a 0; } else {} }\n"
    for i in range(1, 41):
        lib += f"proc f{i}(array a, word n) {{ call f{i-1}(a, n); call f{i-1}(a, n); }}\n"
    p.write_text(lib)
    expect("proc f12 inputs=2 outputs=1 steps<=s+(81917)", invoke("check", p))
    expect("steps<=21990232555517", invoke("price", p, "f40", 0))
    p.write_text(lib + "pool { array a; call f40(a, 1); drop a; }")
    expect("steps<=21990232555520", invoke("check", p))
    invoke("run", p, 20, 3, 41, reject=True)


if __name__ == "__main__":
    with TemporaryDirectory() as temp:
        folder = Path(temp)
        file = folder / "case.lor"
        bounds(file)
        gates(file)
        diagnostics(file)
        linked(folder, file)
        shared(file)
    print("Sweep, relink, diagnostic and shared-call regressions passed.")
