"""Compare allowance providers on identical batches, policy replies and grants."""
import json
from pathlib import Path
from random import Random
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "tests"))
from plugin_meter import MASK, Module
from plugin_values import APP, LIB, LIMITS, SAMPLE, compare, price
from plugins import WABT, expect, invoke, report

FAST = LIB.with_name("allowance-fast.lorlib")
SWAP = ("--replace", LIB, FAST)


def build(client, path, flags, lower):
    text = invoke("compile", client, path, *flags)
    assert invoke("certify", client, path, *flags) == text
    for n in (0, 1, 2, 6, 64, 511, 512):
        raw = invoke("certify", client, path, *flags, "--lengths", n, "--quote-json")
        q = json.loads(raw)["source"]
        steps, cells, frames = price(n)
        assert q == dict(steps=steps-(8*n*n if lower else 0), cells=cells,
                         frames=frames, calls=1+min(256, 2*n//3))
    return report(text)


def examples():
    yield "sample", SAMPLE, LIMITS, 4400
    yield "odd", SAMPLE[:-1], LIMITS, 3700
    yield "wrapped", [0, MASK, 0, 1], {0:MASK}, 0
    yield "missing", SAMPLE, {501:3500}, 4400
    yield "denied cap", SAMPLE, {501:0, 733:1200}, 4400
    rng = Random(5003)
    for count in (32, 256):
        for label, keys in [("repeat", [7]*count), ("distinct", list(range(count))),
                            ("mix", [rng.randrange(16) for _ in range(count)])]:
            words = [x for key in keys for x in (key, 1)]
            yield f"{label}-{count}", words, dict.fromkeys(keys, count), count


def main(tmp):
    invoke("check", FAST, "--against", LIB)
    # Pin the original public price in a temporary client. Its grant is
    # unchanged on replacement, including at the empty input.
    pinned = tmp / APP.name
    old = tmp / LIB.name
    old.write_text(LIB.read_text())
    pinned.write_text(APP.read_text().replace("upto 512",
        "upto 512 budget steps 21*n*n + 22*n + 21 width 2*n"))
    plans = []
    for name, flags in [("original", ()), ("fast", SWAP)]:
        path = tmp / (name + ".wasm")
        print(name, build(APP, path, flags, bool(flags)))
        build(pinned, tmp / ("pinned-" + path.name), ("--replace", old, FAST) if flags else (), False)
        meter = Module(path.read_bytes()) if WABT else None
        plans.append((path, meter, flags))
        # The unpinned client can admit the same request at a lower price.
        line = invoke("run", APP, ",".join(map(str, SAMPLE)), 813, 30, 1, 3, 4400,
                      "--lookup", "501=3500,733=1200", *flags)
        expect("status=4" if flags else "status=0", line)
    print("batch  (original work, ops)  (fast work, ops)")
    for label, batch, limits, total in examples():
        args = [*price(len(batch)), 257, total]
        # Compare the typed execution and checked binary to the payment
        # oracle. Also replay short batches independently over WABT's listing.
        print(label, *(compare(APP, path, meter if len(batch) <= 64 else None,
                               batch, limits, args, swap=flags) for path, meter, flags in plans))


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        main(Path(folder))
