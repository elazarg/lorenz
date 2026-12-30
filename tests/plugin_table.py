"""Compare installation prices with certificates for individual requests."""
import json
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

from source import ROOT, expect, invoke

EX = ROOT / "examples/plugins"


def coverage(tmp, src, upper, options=(), words=(), sample=()):
    wasm = tmp / (src.stem + ".wasm")
    invoke("compile", src, wasm, *options)
    req = ("certify", src, wasm, *options, *words, "--lengths")
    raw = invoke(*req, upper, "--quote-table")
    doc = json.loads(raw)
    rows = doc["rows"]
    assert doc["schema"] == "lorenz.table.v1" and len(rows) == upper + 1
    top = doc["base"]
    assert top["lengths"] == [upper]
    assert all(len(row) == 5 and row[4] <= doc["imageOps"] for row in rows)
    for n in {0, upper, *sample}:
        steps, cells, frames, calls, ops = rows[n]
        reconstructed = dict(top, lengths=[n], source=dict(steps=steps, cells=cells,
                             frames=frames, calls=calls), guest=dict(top["guest"], ops=ops))
        single = json.loads(invoke(*req, n, "--quote-json"))
        assert reconstructed == single, (src, n, reconstructed, single)
    # The deployment cap still applies to the whole image, even if
    # only the zero-length price was requested.
    expect("exceeds target limits", invoke(*req, 0, "--quote-table",
                                           "--ops", doc["imageOps"] - 1, reject=True))
    print(src.name, len(rows), "prices in", len(raw) + 1, "bytes")
    return req


def exercise(tmp):
    req = coverage(tmp, EX / "unvarint.lor", 13104, ("--byte-input",), sample=(1, 127, 2560, 13103))
    table = (*req, 0, "--quote-table")
    for extra, message in [(("--quote-table",), "duplicate --quote-table"),
                           (("--quote-json",), "choose"), (("--request-ops", 1), "single request")]:
        expect(message, invoke(*table, *extra, reject=True))
    for n, message in [(13105, "exceeds"), (65537, "65536"), ("0,1", "single reader")]:
        expect(message, invoke(*req, n, "--quote-table", reject=True))
    expect("requires certify", invoke(*req[:-1], "--quote-table", reject=True))
    expect("requires certify", invoke("target", EX / "unvarint.lor",
                                      "--lengths", 0, "--quote-table", reject=True))
    coverage(tmp, EX / "rgba.lor", 9, ("--byte-input",), sample=range(1, 9))
    coverage(tmp, EX / "paths32.lor", 128, ("--packed",), sample=(1, 31, 32, 33))
    coverage(tmp, EX / "allowance.lor", 512,
             ("--replace", EX / "allowance.lorlib", EX / "allowance-rows.lorlib"),
             sample=(1, 2, 3, 6, 255, 510, 511))
    req = coverage(tmp, EX / "alarms.lor", 64, words=("--words", "1,8"), sample=(1, 7, 8, 9))
    expect("requires --words", invoke(*req[:3], "--lengths", 1, "--quote-table", reject=True))
    req = coverage(tmp, ROOT / "lib/append.lorlib", 768,
                   ("--owner", "appendAll", "--upto", 4096), sample=(1, 2, 3, 767))
    assert json.loads(invoke(*req, 0, "--quote-table"))["base"]["ownerABI"] == "extend-v1"
    src = EX / "payout-lengths.lor"
    wasm = tmp / "two.wasm"
    invoke("compile", src, wasm)
    expect("expected 2 plugin input lengths",
           invoke("certify", src, wasm, "--lengths", 1, "--quote-table", reject=True))


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        exercise(Path(directory))
    if node := shutil.which("node"):
        subprocess.run([node, "tests/install.mjs"], cwd=ROOT, check=True, timeout=90)
