"""Check target selection and replay against submitted open Wasm."""
from pathlib import Path
from tempfile import TemporaryDirectory

from plugin_meter import Module
from plugin_readers import LENGTHS, SWAP as PAYOUT_SWAP, request_ops
from plugins import ENTRY, EX, NODE, ROOT, SWAP, WABT, engine, expect, invoke, report


def choices():
    for src in sorted(EX.glob("*.lor")):
        yield src, ()
        if src == ENTRY:
            yield src, SWAP
        elif src.stem.startswith("payout"):
            yield src, PAYOUT_SWAP


def compare(folder):
    reduced = 0
    for i, (src, extra) in enumerate(choices()):
        old, new = (folder / f"{i}-{label}.wasm" for label in ("base", "best"))
        ref = invoke("compile", src, old, *extra, "--baseline")
        text = invoke("compile", src, new, *extra, "--min", "ops")
        assert invoke("certify", src, old, *extra) == ref
        assert invoke("certify", src, new, *extra) == text == invoke("target", src, *extra)
        base, best = report(ref), report(text)
        assert best["ops"] <= base["ops"]
        if best["ops"] < base["ops"]:
            reduced += 1
            cap = ("--ops", best["ops"])
            invoke("target", src, *extra, *cap, "--baseline", reject=True)
            invoke("certify", src, old, *extra, *cap, reject=True)
            assert invoke("target", src, *extra, *cap, "--candidate", old) == text
        small = report(invoke("target", src, *extra, "--min", "bytes"))
        assert small["bytes"] <= min(best["bytes"], base["bytes"])
        print(src.stem + ("-replacement" if extra else ""), base["ops"], best["ops"],
              base["bytes"], best["bytes"])
        if src == LENGTHS:
            print("4,128", *(request_ops(src, f, [4, 128], extra) for f in [old, new]))
    assert reduced > 0


def row_baseline(folder):
    # A full-range cursor and a cursor specialized to the declared
    # capacity are distinct even in the absence of a query helper.
    for name, flags in (("rgba", ["--byte-input"]), ("allowance-rows", [])):
        src = EX / (name + ".lor")
        old, new = folder / (name + "-full.wasm"), folder / (name + "-specialized.wasm")
        ref = invoke("compile", src, old, *flags, "--baseline")
        best = invoke("compile", src, new, *flags)
        assert old.read_bytes() != new.read_bytes()
        assert invoke("certify", src, old, *flags) == ref
        assert invoke("certify", src, new, *flags) == best
        assert invoke("target", src, *flags, "--candidate", old) == best


def tradeoff(folder):
    """A single operation objective would lose a useful implementation."""
    src = ROOT / "experiments/review/choose.lor"
    short, fast = folder / "short.wasm", folder / "fast.wasm"
    shapes = ("--lengths", 5)
    small_text = invoke("compile", src, short, "--min", "bytes", *shapes)
    fast_text = invoke("compile", src, fast, "--min", "ops", *shapes)
    small, few = report(small_text), report(fast_text)
    assert small["bytes"] < few["bytes"] and small["ops"] > few["ops"]
    assert small["stack"] > few["stack"] and small["control"] < few["control"]
    small_cap, fast_cap = (request_ops(src, file, [5]) for file in (short, fast))
    assert fast_cap < small_cap
    assert invoke("target", src, "--control", small["control"], *shapes) == small_text
    assert invoke("target", src, "--min", "bytes", "--stack", few["stack"], *shapes) == fast_text
    assert invoke("target", src, "--min", "bytes", "--request-ops", fast_cap, *shapes) == fast_text
    assert invoke("target", src, "--candidate", short, "--min", "ops", *shapes) == fast_text
    invoke("certify", src, short, "--request-ops", fast_cap, *shapes, reject=True)
    no_fit = invoke("target", src, "--bytes", small["bytes"], "--ops", few["ops"], reject=True)
    for k in [small["ops"], few["ops"]]:
        expect(f"ops={k} ", no_fit)
    xs = [0, 1, 9, 0x80000000, 0xffffffff]
    for f, cap in [(short, small_cap), (fast, fast_cap)]:
        meter = Module(f.read_bytes()) if WABT else None
        rows, results = [], []
        for cutoff in [0, 1, 9, 10, 0xffffffff]:
            args = [72, 10, 1, 1, cutoff]
            payload = [(((x+5)*9+6) if x < cutoff else (x*3+2)*5) & 0xffffffff for x in xs]
            rows.append([xs, args, True])
            results.append(dict(status=4, sent=payload, spent=1, remaining=0))
            text = invoke("trace", src, "--wasm", f, ",".join(map(str, xs)), *args)
            expect("status=4 sent=[" + ",".join(map(str, payload)) + "]", text)
            if meter:
                r = meter.run(xs, [len(xs), *args], limit=cap)
                assert r.sent == payload
                expect(f"ops={r.ops} stack={r.stack} control={r.control}", text)
        if NODE:
            assert engine(f, rows) == results
    print("Checked byte, control, stack, operation and request tradeoffs", few, small)


def feedback(folder):
    # A range inferred from the target op proves this test can never
    # succeed, even though it still mentions the unknown input.
    source = folder / "mask.lor"
    source.write_text("""stream mask(mut array dst, array xs) returns word steps infer {
  for x in xs {
    if (x & 255) > 255 { emit dst x; }
    else { emit dst 9; }
  }
  return 1;
}
plugin mask upto 512 publish with quota(Calls);
""")
    old = report(invoke("target", source, "--baseline"))
    file = folder / "mask.wasm"
    selected = report(invoke("compile", source, file))
    assert selected["control"] < old["control"] and selected["ops"] < old["ops"]
    assert report(invoke("certify", source, file)) == selected
    if WABT:
        assert "i32.and" not in {name for name, _ in Module(file.read_bytes()).code}
    args = [0xffffffff, 8, 1, 1]
    xs = [0, 255, 256, 0xffffffff]
    expect("sent=[9,9,9,9]", invoke("trace", source, "--wasm", file, ",".join(map(str, xs)), *args))
    if NODE:
        assert engine(file, [[xs, args, True]])[0]["sent"] == [9]*len(xs)


def frames(folder):
    raw = folder / "request"
    raw.write_bytes(bytes([42, 0, 0, 7, 0, 1]))
    args = [59, 12, 1, 1]
    source = invoke("run", ENTRY, "--bytes", raw, *args)
    prices = []
    for label, opts in (("old", ["--baseline"]), ("new", [])):
        f = folder / (label + ".wasm")
        invoke("compile", ENTRY, f, *opts)
        ns = ["--lengths", "6"]
        k = request_ops(ENTRY, f, [6])
        prices.append(k)
        invoke("certify", ENTRY, f, *ns, "--request-ops", k)
        invoke("certify", ENTRY, f, *ns, "--request-ops", k - 1, reject=True)
        prefix = ("trace", ENTRY, "--wasm", f)
        sample = invoke(*prefix, "--bytes", raw, *args)
        assert sample == invoke(*prefix, "42,0,0,7,0,1", *args)
        assert sample.splitlines()[0] == source
        expect("work=46 cells=9 frames=1", sample)
        expect("status=0", invoke(*prefix, "--bytes", raw, 58, 12, 1, 1))
        expect("status=3", invoke(*prefix, "--bytes", raw, *args, "--refuse"))
        invoke(*prefix, "--bytes", raw, *args, *SWAP, reject=True)
        if not opts:
            assert sample == invoke("trace", ENTRY, "--bytes", raw, *args)
        if WABT:
            r = Module(f.read_bytes()).run(list(raw.read_bytes()), [6, *args], limit=k)
            expect(f"ops={r.ops} stack={r.stack} control={r.control}", sample)
        if NODE:
            assert engine(f, [[list(raw.read_bytes()), args, True]]) == [
                dict(status=4, sent=[42, 0, 7], spent=1, remaining=0)]
    assert prices[1] < prices[0]
    slim = folder / "three-slots.wasm"
    middle = report(invoke("compile", ENTRY, slim, "--stack", 3))
    small = report(invoke("target", ENTRY))
    assert (middle["stack"], small["stack"]) == (3, 4)
    assert middle["ops"] == small["ops"] and middle["bytes"] > small["bytes"]
    assert middle == report(invoke("certify", ENTRY, slim, "--stack", 3))
    invoke("certify", ENTRY, folder / "new.wasm", "--stack", 3, reject=True)
    expect("ops=202 ", invoke("trace", ENTRY, "--wasm", slim, "--bytes", raw, *args))
    failure = invoke("target", ENTRY, "--lengths", 6, "--request-ops", 0, reject=True)
    expect(f"ceiling of {prices[1]} guest operations", failure)
    limits = ["--lengths", 6, "--request-ops", prices[1]]
    invoke("target", ENTRY, *limits, "--baseline", reject=True)
    assert invoke("target", ENTRY, *limits) == invoke("certify", ENTRY, folder / "new.wasm", *limits)
    bad = folder / "corrupt.wasm"
    bad.write_bytes((folder / "new.wasm").read_bytes() + b"\0")
    invoke("trace", ENTRY, "--wasm", bad, "-", *args, reject=True)
    invoke("target", ENTRY, "--candidate", folder / "old.wasm", "--candidate", bad, reject=True)
    invoke("run", ENTRY, "--wasm", folder / "new.wasm", "-", *args, reject=True)
    print("Checked both plans, two request caps, independent trace and invalid submissions")


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        row_baseline(Path(tmp))
        compare(Path(tmp))
        frames(Path(tmp))
        tradeoff(Path(tmp))
        feedback(Path(tmp))
