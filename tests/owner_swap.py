"""Exercise ordered provider swaps on an unchanged owning client and its transport."""
import argparse
from pathlib import Path
import random
from tempfile import TemporaryDirectory

import source
from owner_compile import DRIVER, quote
from owner_stream import FRAME, plan, replay, result
from owner_transform import driver
from plugin_meter import MASK, Module
from plugins import ROOT, WABT, expect, invoke, report

OLD = ROOT / "lib/framing.lorlib"
FAST = FRAME.with_name("framing-fast.lorlib")
OPTIONS = ("--owner", "frame", "--upto", 4096, "--pages", 1)
SWAP = ("--replace", OLD, FAST)


def inputs():
    rng = random.Random(8021)
    yield [42, 0, 7]
    yield []
    yield [MASK]
    for n in (2, 4, 11, 24, 63):
        yield [rng.choice((0, 0, rng.getrandbits(32))) for _ in range(n)]
    for n in (2047, 2048, 4096):
        yield [0]*n


def requests(fast):
    for xs in inputs():
        n = len(xs)
        data, once = plan("frame", xs, [])
        if fast:
            # Replace the counter's initialization, updates and read by len(payload).
            once -= 2 + 4*n
        cut = n + 2 + len(data)
        for cells in (n+2, cut-1, cut, cut+1):
            packet = result("frame", xs, data, once, 4096, cells)
            if packet is None:
                yield xs, [MASK, cells, 2], None
                continue
            steps = packet[-6]
            yield xs, [steps, cells, 2], packet
            yield xs, [steps-1, cells, 2], None
            if xs == [42, 0, 7] and cells == 11:
                assert steps == (88 if fast else 130)
                yield xs, [93, cells, 2], packet if fast else None


def compare(tmp):
    # The typed driver's independent reference uses an ordinary import.
    client = tmp / "client.lorlib"
    provider = tmp / "provider.lorlib"
    provider.write_bytes(FAST.read_bytes())
    client.write_text(FRAME.read_text().replace("../../lib/framing.lorlib", provider.name))
    old, new = tmp / "old.wasm", tmp / "new.wasm"
    original, count = None, 0
    for path, wasm, swap in [(FRAME, old, ()), (client, new, SWAP)]:
        cases = list(requests(bool(swap)))
        driver(path, {"frame": cases})
        args = (*OPTIONS, *swap)
        text = invoke("compile", FRAME, wasm, *args)
        assert invoke("certify", FRAME, wasm, *args) == text
        assert invoke("target", FRAME, *args) == text
        quotes = {len(xs): quote(FRAME, wasm, args, len(xs)) for xs in inputs()}
        for n, q in quotes.items():
            assert q["ownerABI"] == "rewrite-v2"
            assert q["source"]["steps"] == (14*n+177 if swap else 18*n+179)
        meter = Module(wasm.read_bytes()) if WABT else None
        count += replay(wasm, meter, quotes, cases, 4096, original)
        if not swap:
            original = quotes
    assert old.read_bytes() != new.read_bytes()
    invoke("certify", FRAME, old, *OPTIONS, *SWAP, reject=True)
    invoke("certify", FRAME, new, *OPTIONS, reject=True)
    expect("exceeds target limits", invoke("target", FRAME, *OPTIONS, *SWAP,
                                           "--ops", report(text)["ops"]-1, reject=True))
    return count


def contracts(tmp):
    alias, changed, guarded = (tmp / f"{s}.lorlib" for s in ("alias", "changed", "guarded"))
    alias.write_text(OLD.read_text().replace("dst", "wire"))
    changed.write_text(OLD.read_text().replace("x == 0", "x == 1"))
    guarded.write_text(FAST.read_text()
                       .replace("  for x in payload {",
                                "  if len(payload) == 0 {} else {\n    for x in payload {")
                       .replace("  emit dst 0;\n  emit dst 1;", "  }\n  emit dst 0;\n  emit dst 1;"))
    for provider in (alias, changed, guarded, FAST):
        invoke("check", provider, "--against", OLD)

    def target(*args, **kw):
        return invoke("target", FRAME, *OPTIONS, "--replace", OLD, *args, **kw)

    # A cheaper library can cost more to transport. Another compatible
    # library changes the data with no change in its admission threshold.
    expect("cannot preserve transport grants", target(guarded, reject=True))
    target(changed)
    expect("cannot prove matching", target(changed, "--same", reject=True))
    expect("cannot prove identical admission", target(FAST, "--same", reject=True))
    expect("owner return format changed", invoke(
        "target", DRIVER / "cases.lorlib", "--owner", "insort_right", "--upto", 4096,
        "--replace", ROOT / "lib/insert.lorlib", ROOT / "examples/lib/append-only.lorlib",
        reject=True))

    # Every step is checked against the immediately preceding graph.
    invoke("certify", FRAME, tmp / "old.wasm", *OPTIONS, "--replace", OLD, alias, "--same")
    invoke("certify", FRAME, tmp / "new.wasm", *OPTIONS, "--replace", OLD, alias,
           "--replace", alias, FAST)
    expect("not an import", target(alias, *SWAP, reject=True))
    expect("cannot prove matching", target(changed, "--replace", changed, OLD,
                                           "--same", reject=True))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lorenz", type=Path, default=ROOT / ".lake/build/bin/lorenz")
    source.CLI = parser.parse_args().lorenz.resolve()
    with TemporaryDirectory() as folder:
        total = compare(Path(folder))
        contracts(Path(folder))
    print(f"Checked ordered owner provider swaps and {total} requests")
