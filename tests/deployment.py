"""Check both pool storage policies. Run after lake build lorenz."""
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from wasm import MAX, NODE, SAMPLE, WABT, call, engine, price, reference
from wasm_limits import ZERO, kernel

FLAG = "--from-header"


def deploy(src, dst, floor, *options):
    report = call("compile", src, dst, FLAG, *options)
    assert f"from-header cells>={floor}" in report and "all-denial" not in report
    bill = price(report)
    assert bill["bytes"] == dst.stat().st_size
    caps = [item for key, value in bill.items() for item in ("--" + key, value)]
    review = call("certify", src, dst, FLAG, *caps)
    assert price(review) == bill and f"from-header cells>={floor}" in review
    if WABT:
        subprocess.run([WABT, dst], check=True, timeout=10)
    return bill


def compare(src, dst, floor, samples):
    if NODE:
        expected = ["denied" if b[1] < floor else reference(src, b) for b in samples]
        assert engine(dst, samples) == expected


def policies(root):
    # Ingest ordinarily admits seven and eight cells. At eleven, delivery
    # needs fewer steps than the header provides.
    full = root / "full.wasm"
    gated = root / "gated.wasm"
    assert "from-header" not in call("compile", SAMPLE, full)
    assert reference(SAMPLE, (49, 7, 2)) != "denied"
    assert reference(SAMPLE, (46, 11, 2)) != "denied"
    bill = deploy(SAMPLE, gated, 9)
    samples = [(d, n, f) for d in (45, 46, 49, 55, 56) for n in (7, 8, 9, 10, 11) for f in (1, 2)]
    samples += [(0, 0, 0), (MAX, 8, MAX), (MAX, MAX, MAX)]
    compare(SAMPLE, gated, 9, samples)
    compare(SAMPLE, full, 0, [(49, 7, 2), (56, 9, 2)])
    call("certify", SAMPLE, gated, error="wrong admission")
    call("certify", SAMPLE, full, FLAG, error="cells=0..8")
    call("target", SAMPLE, FLAG, "--candidate", full, error="external-1 rejected")
    call("target", SAMPLE, FLAG, "--candidate", gated)
    call("certify", SAMPLE, gated, FLAG, "--ops", bill["ops"] - 1, error="no validated candidate")
    deploy(SAMPLE, root / "linear.wasm", 9, "--baseline")
    call("target", SAMPLE, FLAG, FLAG, error="duplicate --from-header")
    call("target", "examples/words.lor", "--word", "pairScore", FLAG, error="incompatible with --word")
    src = root / "pool.lor"
    dst = root / "unused.wasm"
    for text in ("pool {}", "fn main() { tick 1; }"):
        src.write_text(text)
        call("compile", src, dst, FLAG, error="requires a named pool with explicit")
    src.write_text("pool steps 5 cells 2 frames 0 delivers ([8]) { array a; push a 7; drop a; }")
    call("compile", src, dst, FLAG, error="expected drops=[[8]]")
    assert not dst.exists()
    quota = Path("examples/quotas/exact.lor")
    out = root / "quota.wasm"
    deploy(quota, out, 3, "--allow", "Calls=5")
    call("certify", quota, out, FLAG, "--allow", "Calls=4", error="caller allows 4")
    compare(quota, out, 3, [(11, 2, 1), (11, 3, 1), (11, MAX, 1)])

    results = Path("examples/quotas/results.lor")
    out = root / "results.wasm"
    deploy(results, out, 10, "--allow", "Calls=3")
    assert "publish length=1" in reference(results, (22, 3, 1))
    compare(results, out, 10, [(22, 3, 1), (22, 9, 1), (21, 10, 1), (22, 10, 1), (26, MAX, 1)])


def boundaries(root):
    src = root / "boundary.lor"
    src.write_text("pool steps 0 cells 0 frames 0 delivers () {}")
    zero = root / "zero.wasm"
    deploy(src, zero, 0)
    call("certify", src, zero)
    compare(src, zero, 0, [(0, 0, 0), (MAX, MAX, MAX)])
    for steps, cells, frames in [(MAX, MAX, MAX), (MAX+1, 2, 0), (5, MAX+1, 0), (5, 2, MAX+1)]:
        src.write_text(f"pool steps {steps} cells {cells} frames {frames} delivers ([7]) "
                       "{ array a; push a 7; drop a; }")
        call("check", src)
        if max(steps, cells, frames) > MAX:
            call("target", src, FLAG, error="unsigned 32-bit")
            assert "all-denial" not in call("target", src)
        else:
            out = root / "last.wasm"
            deploy(src, out, MAX)
            # Steps and frames are still the real gates, even at the floor.
            compare(src, out, MAX, [(MAX, MAX-1, MAX), (4, MAX, MAX), (5, MAX, 0), (MAX, MAX, MAX)])
    src.write_text(f"fn main() {{ tick {MAX}; tick 1; }}")
    denied = root / "denied.wasm"
    assert "all-denial" in call("target", src)
    assert "all-denial" in call("compile", src, denied)
    assert "all-denial" in call("certify", src, denied)
    # The external data segment contains an unreachable receipt.
    other = root / "external.wasm"
    other.write_bytes(kernel(ZERO, arity=3, image=b"VR\x01\0" + bytes(7)))
    assert "all-denial" in call("certify", src, other)
    assert "all-denial" in call("target", src, "--candidate", other)
    src.write_text(f"fn main() {{ tick {MAX}; }}")
    assert "all-denial" not in call("target", src)
    call("certify", src, denied, error="wrong admission")


def cold_branch(root):
    src = root / "cold.lor"
    src.write_text("""
fn count(word x) returns word steps infer {
  let y = x; repeat 60000 { set y = y + 1; } return y;
}
pool steps 20 cells 2 frames 0 delivers ([7]) {
  array a;
  reserve a 1 { fill a 7; } else { word t = count(0); drop t; }
  drop a;
}
""")
    call("check", src)
    call("target", src, error="inconclusive: word evaluation exceeds checker limit")
    out = root / "cold.wasm"
    deploy(src, out, 2)
    compare(src, out, 2, [(MAX, 1, MAX), (7, 2, 0), (7, MAX, 0)])


def replacement(root):
    # The first reservation succeeds on every iteration at 130 cells or
    # more. Only behavior below the public budget distinguishes these
    # providers. Check both binaries against the same one-page cap.
    for retry in ("1", "i"):
        lib = root / f"p{retry}.lorlib"
        lib.write_text("""
export reserveSpace;
proc reserveSpace(array a, word i) ensures a.contents == a.contents {
  reserve a 128 { cancel a; }
  else { reserve a WIDTH upto 128 { cancel a; } else {} }
}
""".replace("WIDTH", retry))
        src = root / f"d{retry}.lor"
        src.write_text(f'use "{lib.name}";\n' + """
pool steps 100234 cells 770 frames 1 {
  word i = 1;
  repeat 128 { array a; call reserveSpace(a, i); drop a; set i = i + 1; }
  drop i; array done; push done 7; drop done;
}
""")
        assert "suffix=[[7]] proved" in call("portable", src, "--suffix", "7")
        out = root / f"d{retry}.wasm"
        assert deploy(src, out, 770, "--pages", 1)["pages"] == 1
        compare(src, out, 770, [(MAX, 769, MAX), (1660, 770, 1), (1661, 770, 1), (100234, MAX, 1)])
    a, b = root / "p1.lorlib", root / "pi.lorlib"
    assert call("interface", a) == call("interface", b)
    assert "relinked client" in call("relink", root / "d1.lor", a, b)
    call("target", root / "d1.lor", "--pages", 1)
    call("target", root / "di.lor", "--pages", 1, error="no validated candidate")
    call("certify", root / "di.lor", root / "d1.wasm", FLAG, "--pages", 1)

    # A third provider changes the first reservation. It has the same
    # public price, minimum draw and drops, but different receipt events.
    other = root / "other.lorlib"
    other.write_text(a.read_text().replace("reserve a 128", "reserve a i upto 128"))
    revised = root / "other.lor"
    revised.write_text((root / "d1.lor").read_text().replace(a.name, other.name))
    assert call("interface", a) == call("interface", other)
    call("relink", root / "d1.lor", a, other)
    comparison = call("compare", root / "d1.lor", revised, 770)
    assert "same drops" in comparison and comparison.count("minimum draw=1661") == 2
    call("certify", revised, root / "d1.wasm", FLAG, error="wrong admission, usage or events")
    deploy(revised, root / "other.wasm", 770, "--pages", 1)


if __name__ == "__main__":
    with TemporaryDirectory() as temp:
        root = Path(temp)
        policies(root)
        boundaries(root)
        cold_branch(root)
        replacement(root)
    print("Checked WebAssembly header floors, admission witnesses, denials and replacement budgets")
