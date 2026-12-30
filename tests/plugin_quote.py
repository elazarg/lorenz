"""Compare the host quote and first failed gate with certified traces."""
import json
import os
import re
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

from plugin_readers import LENGTHS, wire
from plugins import ENTRY, EX, NODE, SWAP, report
from source import CLI, ROOT, expect, invoke


def check(tmp, name, src, inputs, params, depth, options=()):
    wasm = tmp / (name + ".wasm")
    invoke("compile", src, wasm, *options)
    lengths = list(map(len, inputs))
    args = ["certify", src, wasm, "--lengths", ",".join(map(str, lengths)), *options]
    text = invoke(*args)
    q = json.loads(invoke(*args, "--quote-json"))
    assert q["schema"] == "lorenz.plugin.v1" and q["lengths"] == lengths
    assert isinstance(q["wordCount"], int) and q["wordCount"] >= 0
    costs = report(text)
    for field in ("stack", "control", "locals", "pages", "bytes"):
        assert q["guest"][field] == costs[field]
    assert q["guest"]["ops"] == int(text.split("guest_ops<=")[1]) <= costs["ops"]
    assert q["guest"]["bytes"] == wasm.stat().st_size
    last = text.split("request ")[1]
    assert q["source"] == {k.lower(): int(n) for k, n in
                           re.findall(r"(steps|cells|frames|Calls)<=(\d+)", last)}
    assert q["guest"]["frames"] == depth
    fees = q["guest"]["denialOps"]
    grant = [q["source"][k] for k in ("steps", "cells", "frames", "calls")]
    assert fees["steps"] < fees["cells"] < fees["frames"] <= q["guest"]["ops"]
    for i, axis in enumerate(("steps", "cells", "frames")):
        if grant[i] == 0:  # Empty readers may need no cells.
            continue
        short = grant.copy()
        short[i:] = [0] * (4-i)
        text = invoke("trace", src, "--wasm", wasm, *wire(inputs), *short, *params, *options)
        expect("status=0 sent=none spent=0", text)
        expect("work=0 cells=0", text)
        assert int(re.search(r"\bops=(\d+)", text)[1]) <= fees[axis]
    return wasm, q


def errors(tmp, wasm):
    opts = ["--lengths", "6", "--quote-json"]
    for args in (["certify", ENTRY, wasm, "--quote-json"],
                 ["compile", ENTRY, tmp / "out.wasm", *opts],
                 ["target", ENTRY, *opts]):
        expect("--quote-json requires certify with --lengths", invoke(*args, reject=True))
    assert not (tmp / "out.wasm").exists()
    for extra, reason in [(["--quote-json"], "duplicate --quote-json"),
                          (["--request-ops", "1"], "--request-ops allows"),
                          (["--allow", "Calls=0"], "Calls needs 1")]:
        expect(reason, invoke("certify", ENTRY, wasm, *opts, *extra, reject=True))
    bad = tmp / "truncated.wasm"
    bad.write_bytes(wasm.read_bytes()[:-1])
    invoke("certify", ENTRY, bad, *opts, reject=True)


def main():
    with TemporaryDirectory() as folder:
        tmp = Path(folder)
        words = [[9, 8, 7, 6, 0, 1]]
        original, base = check(tmp, "original", ENTRY, words, [], 1)
        fast, q = check(tmp, "replacement", ENTRY, words, [], 1, SWAP)
        assert base["source"] == q["source"]
        assert [base["guest"]["ops"], q["guest"]["ops"]] == [245, 233]
        errors(tmp, original)
        check(tmp, "empty", ENTRY, [[]], [], 1)
        check(tmp, "unequal", LENGTHS, [[7, 3], [7, 3, 7, 2]], [3], 1)
        check(tmp, "framed", EX / "framed-payout.lor", [[7, 3, 0, 1], [7, 4]], [3], 2)
        if NODE:
            subprocess.run([NODE, ROOT / "tests/plugin_quote.mjs", fast, ENTRY, json.dumps(q),
                            *SWAP, "--request-ops", "233"], cwd=ROOT, check=True, timeout=15,
                           env=dict(os.environ, LORENZ=str(CLI)))
    print("Checked machine-readable reservations and first failed gate charges")


if __name__ == "__main__":
    main()
