"""Check target selection and replay against submitted open Wasm."""
from pathlib import Path
from tempfile import TemporaryDirectory

from plugin_meter import Module
from plugin_readers import LENGTHS, SWAP as PAYOUT_SWAP, request_ops
from plugins import ENTRY, EX, NODE, SWAP, WABT, engine, expect, invoke, report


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
        compare(Path(tmp))
        frames(Path(tmp))
