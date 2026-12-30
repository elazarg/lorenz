"""Rebuild the frozen guests, replay the cases and prove the proposed balances."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check import HERE, ROOT, MODULE, Refusal, build, check, suggest
from emit import proof


EXAMPLES = {"frame-1": "DecodeFrame", "warehouse-1": "OrderStock", "7": "BatchPayments"}


def subjects(folder):
    records = HERE.parents[1] / "review/ceilings/primary.jsonl"
    hints = json.loads((HERE / "hints.json").read_text())
    guests = {}
    for row in map(json.loads, records.read_text().splitlines()):
        seat = row["id"]
        raw = (folder / f"{seat}.wasm").read_bytes()
        digest = sha256(raw).hexdigest()
        assert digest == row["sha256"], seat
        guests[seat] = (raw, row["n"], hints[digest])
    assert len(guests) == 12 and len(hints) == 10
    return guests


def examples(guests):
    """Keep one literal proof per application in the normal Lean build."""
    prefix = f"import {MODULE}\n\n"
    lines = [prefix + """-- Literal guests from experiments/review/ceilings, in order
-- frame-1, warehouse-1 and payment 7. Rebuild and compare with
-- python3 -B experiments/compiler/ceilings/replay.py
set_option Elab.async false
"""]
    for seat, name in EXAMPLES.items():
        lines.append(proof(*guests[seat], name).removeprefix(prefix))
    return "\n".join(lines)


def verify(guests, search, lower):
    assert (ROOT / "Proofs/CeilingExamples.lean").read_text() == examples(guests)
    build()
    done = set()
    for seat, (raw, limit, hint) in guests.items():
        if (raw, limit) in done:
            continue
        if search:
            assert suggest(raw, limit) == hint, f"proposal changed for {seat}"
        result, _ = check(raw, limit, hint)
        print(seat, "proved", result["instructions"], flush=True)
        if lower:
            # This tests failure of these particular witnesses. A different
            # invariant or bill may well yield a tighter proof.
            try:
                check(raw, limit, dict(hint, budget=hint["budget"] - 1))
            except Refusal as exc:
                message = str(exc)
                if "error:" not in message or any(
                        e in message for e in ["timeout", "memory", "heartbeats", "recursion depth"]):
                    raise
                print(seat, "refused one less with the same balances", flush=True)
            else:
                raise AssertionError(f"reconsider the proposed bill for {seat}")
        done.add((raw, limit))
    assert len(done) == 10
    print("Checked ten distinct modules across all twelve submissions.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without Python optimization.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--search", action="store_true", help="also repeat the optional Z3 search")
    parser.add_argument("--lower", action="store_true", help="also try lowering each budget by one")
    args = parser.parse_args()
    with TemporaryDirectory() as temp:
        out = Path(temp) / "modules"
        subprocess.run(["node", "subjects.mjs", str(out)], cwd=HERE, check=True)
        verify(subjects(out), args.search, args.lower)
