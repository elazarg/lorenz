"""Cross the eight unchanged supplier files with every final booking."""
from hashlib import sha256
import json
from pathlib import Path
from subprocess import run
import sys
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
CLI = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else ROOT / ".lake/build/bin/lorenz"
ATTEMPTS = [HERE / "attempts" / str(i) for i in range(1, 9)]
ORDINARY = ("YY......", ".Y......", "..Y...Y.", "...Y....",
            "....Y...", ".....Y..", "......Y.", "..Y...YY")
REFUSED = {(3, 4), (7, 4), (8, 4)}


def call(*args, refusal=None):
    p = run([CLI, *map(str, args)], capture_output=True, text=True, timeout=30)
    if refusal is not None:
        assert p.returncode == 1 and refusal in p.stderr and not p.stdout, (args, p.stdout, p.stderr)
        return
    assert p.returncode == 0, (args, p.stderr)
    return p.stdout


def snapshot():
    return {p: sha256(p.read_bytes()).digest() for folder in ATTEMPTS for p in (
        folder / "design/client.lor", folder / "design/bins.lorlib", folder / "supply/swap.lorlib")}


def quote(client, image, flags, lengths="6,1"):
    q = json.loads(call("certify", client, image, *flags, "--pages", 1, "--lengths", lengths,
                        "--quote-json"))
    assert q["guest"]["pages"] == 1 and q["guest"]["bytes"] == image.stat().st_size
    return q["source"]


def run_guests(guests):
    # Invoke the actual Wasm images, including each one-unit refusal.
    code = """
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {load} from './tools/plugin.mjs'
for (const [path, q] of JSON.parse(readFileSync(0, 'utf8'))) {
  const run = load(readFileSync(path))
  for (const short of [-1, 0, 1, 2]) {
    const grant = [q.steps, q.cells, q.frames, 1, 10]
    if (short >= 0) --grant[short]
    let called = false
    const got = run([[17,7,3,18,5,2], [18]], grant, () => { called = true; return true })
    assert.equal(called, short < 0)
    assert.deepEqual(got, short < 0
      ? {status:4, sent:[17,6], spent:1, remaining:0}
      : {status:0, sent:null, spent:0, remaining:1})
  }
}
"""
    run(["node", "--input-type=module", "-e", code], input=json.dumps(guests),
        text=True, check=True, timeout=60, cwd=ROOT)


def cross(tmp):
    before = snapshot()
    guests = []
    ordinary = 0
    matching = 0
    for i, design in enumerate(ATTEMPTS, 1):
        client, old = design / "design/client.lor", design / "design/bins.lorlib"
        original = tmp / f"original{i}.wasm"
        call("compile", client, original, "--pages", 1)
        expected = quote(client, original, ())
        if i in (3, 7, 8):
            # The pass has four fewer steps than the whole plugin quote.
            gap = quote(client, original, (), "72,0")["steps"] - 4
            assert gap == {3: 1648, 7: 1568, 8: 1696}[i] < 1700
        deny = HERE / "control/refuse.lorlib"
        assert "identical admission gates" in call("relink", client, old, deny, "--fit")
        call("relink", client, old, deny, "--fit", "--same", refusal="cannot prove matching")
        row = []
        for j, supplier in enumerate(ATTEMPTS, 1):
            new = supplier / "supply/swap.lorlib"
            swap = ("--replace", old, new, "--fit")
            fits = ORDINARY[i-1][j-1] == "Y"
            result = call("relink", client, old, new, refusal=None if fits else "pass price unproved")
            if fits:
                assert "identical admission gates" in result
                ordinary += 1
            image = tmp / f"fit{i}-{j}.wasm"
            if (i, j) in REFUSED:
                for args in [("relink", client, old, new, "--fit"), ("compile", client, image, *swap)]:
                    call(*args, refusal="pass price unproved")
                assert not image.exists()
                row.append(".")
                continue
            assert "identical admission gates" in call("relink", client, old, new, "--fit")
            call("compile", client, image, *swap, "--pages", 1)
            assert quote(client, image, swap) == expected
            guests.append((str(image), expected))
            strict = run([CLI, "relink", client, old, new, "--fit", "--same"],
                         capture_output=True, text=True, timeout=30)
            if strict.returncode:
                assert j == 4 and strict.returncode == 1 and "cannot prove matching" in strict.stderr, strict
                row.append("?")
            else:
                assert "identical admission gates and offers" in strict.stdout
                # Use the same file the engine is about to execute.
                assert quote(client, image, (*swap, "--same")) == expected
                matching += 1
                row.append("Y")
        print(i, "ordinary", ORDINARY[i-1], "fit + same", "".join(row))
    assert (ordinary, len(guests)) == (12, 61)
    assert 56 <= matching <= len(guests)
    run_guests(guests)
    assert snapshot() == before
    print(f"12/64 ordinary, 61/64 fitted, {matching}/64 with matching offers")
    print("244 Wasm requests, all 24 source files unchanged")


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        cross(Path(folder))
