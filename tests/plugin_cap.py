"""A loop's runtime count can cap scratch below its structural width."""
from pathlib import Path
from tempfile import TemporaryDirectory

from plugin_chain import compare
from plugin_meter import MASK
from plugin_readers import compile_checked
from plugins import NODE, engine, expect, invoke

HEAD = "stream copies(mut array d, array a, word request)"
BODY = """
  let n = min(request, len(a));
  repeat min(n,7) {
    set n = 0;
    emit d request;
  }
"""
CONTRACT = "budget steps 100 width min(n,7)"
CLIENT = "plugin copies upto 128 accept 1 publish with quota(Calls);"


def source(body=BODY, policy=CONTRACT, client=CLIENT):
    return f"{HEAD} {policy} {{\n{body}}}\n{client}\n"


def quotes(tmp):
    # A provider can publish the proved cap. A client can continue to
    # buy the larger threshold and thereby preserve an earlier denial.
    capped = tmp / "copies.lorlib"
    capped.write_text("export copies;\n" + source(client=""))
    alternate = tmp / "other.lorlib"
    alternate.write_text(capped.read_text().replace("set n = 0;", "").replace("request", "count"))
    pinned = CLIENT.replace("accept 1", "budget steps 100 width 7 accept 1")
    checked = []
    for key, client in (("current", CLIENT), ("pinned", pinned)):
        src = tmp / (key + ".lor")
        src.write_text('use "copies.lorlib";\n' + client)
        for variant in ((), ("--replace", capped, alternate)):
            wasm = tmp / (key + ("-swap" if variant else "") + ".wasm")
            meter, bill = compile_checked(src, wasm, 1, variant, limit=128)
            rows, replies = [], []
            for n in (0, 1, 6, 7, 8, 128):
                width = min(n, 7) if key == "current" else 7
                expect("width proof by repeat count structural=7",
                       invoke("price", src, "copies", n, *variant))
                for k in (0, 1, 7, 8, MASK):
                    out = [k] * min(n, k, 7)
                    for r, reads in compare(src, wasm, variant, meter, bill, rows, replies, [list(range(n))],
                                            [k], (106, n+width, None), out, trace=k == MASK, full=k == 1):
                        assert not reads and r.stores == len(out)
            if NODE:
                assert engine(wasm, rows) == replies
            checked.append(len(rows))
    # Empty input costs zero cells under the cap, so there is no
    # one-cell-short grant to probe in either inferred run.
    assert checked == [59, 59, 60, 60]
    return sum(checked)


def paths(tmp):
    src = tmp / "path.lor"
    good = [
        "repeat min(7,len(a)) { emit d 9; }",
        "repeat min(7,request & len(a)) { emit d 0; }",
        "repeat min(request, len(a)) { emit d 1; break; }",
        """let x = len(a);
        if request { set x = min(request,x); } else { set x = 0; }
        repeat min(7,x) { if request { emit d 1; } else { emit d 2; } }""",
        """let x = min(len(a),request);
        for item in a { if item { break; } }
        repeat min(x,7) { emit d 1; }""",
        """if request { repeat min(6,len(a)) { emit d 1; } }
        else { repeat min(7,len(a)) { emit d 2; } }""",
    ]
    bad = [
        # Unconstrained even when a is empty.
        "repeat min(7,request) { emit d 1; }",
        "repeat min(7,max(request,len(a))) { emit d 1; }",
        "let x = len(a); if request { set x = request; } repeat min(7,x) { emit d 1; }",
        "let x = len(a); for item in a { set x = item; } repeat min(x,7) { emit d 1; }",
        # At n=1 two emissions are possible, including before rollback.
        "repeat min(3,len(a)) { emit d 1; emit d 2; finish d 0; }",
        "repeat min(3,len(a)) { emit d 1; } repeat min(3,len(a)) { emit d 2; }",
        "repeat min(7,len(a)) { emit d 1; } emit d 3;",
        "repeat min(8,len(a)) { emit d 1; }",
    ]
    for body in good + bad:
        src.write_text(source(body, "budget steps 500*n + 100 width min(n,7)"))
        if body in bad:
            expect("width estimate", invoke("check", src, reject=True))
        else:
            invoke("check", src)
    for cap in ("-1", "len(a)", "n"):
        src.write_text(source(policy=CONTRACT.replace("n,7", "n," + cap)))
        expect("nonnegative cap", invoke("check", src, reject=True))
    src.write_text(source(policy=CONTRACT + " + len(a)"))
    expect("use either reader lengths", invoke("check", src, reject=True))
    # Loan and stream prices use the same common term and growth estimate.
    loan = tmp / "identity.lorlib"
    loan.write_text("export identity;\nfn identity(mut array a) budget steps min(n,4) + 2 { }\n")
    for n in (0, 2, 4, 5):
        expect(f"public steps<=min(n,4)+2 growth=Theta(1) n={n} value={min(n,4)+2}",
               invoke("growth", loan, "identity", "--at", n))
    return len(good) + len(bad) + 8


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        tmp = Path(folder)
        print(f"Checked {quotes(tmp)} capped and pinned requests and {paths(tmp)} count bounds")
