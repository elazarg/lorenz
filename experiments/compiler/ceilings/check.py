"""Prove an instruction bound on a validated Wasm export with the Lean kernel."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from emit import proof

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
MODULE = "Lorenz.Wasm.Ceiling.Proof"

AUDIT = """
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for ax in ← Lean.collectAxioms ``Lorenz.Wasm.Ceiling.Submitted.checked do
    unless allowed.contains ax do throwError "unexpected axiom {ax}"
  Lean.logInfo "audited"
"""


class Refusal(Exception):
    """No certificate was issued."""


def build():
    subprocess.run(["lake", "build", MODULE], cwd=ROOT, check=True, stdout=sys.stderr)


def suggest(raw, limit):
    # Bound the whole search in addition to its individual solver queries.
    child = subprocess.run([sys.executable, "-B", str(HERE / "propose.py"), "-", str(limit)],
                           input=raw, stdout=subprocess.PIPE, timeout=120)
    if child.returncode:
        raise Refusal("proposal failed " + child.stdout.decode(errors="replace").strip())
    return json.loads(child.stdout)


def kernel(text):
    # Only run fixed syntax with embedded numbers. Never load a supplied Lean file.
    with TemporaryDirectory() as tmp:
        src = Path(tmp) / "Check.lean"
        src.write_text("import Lean.Util.CollectAxioms\n" + text + AUDIT)
        run = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "-M", "4096", str(src)],
                             cwd=ROOT, stdout=subprocess.PIPE, text=True, timeout=240)
        if run.returncode or run.stdout.strip() != "audited":
            raise Refusal("no checked proof\n" + run.stdout[:1600])


def check(raw, limit, hint=None):
    if type(limit) is not int or not 0 <= limit < 2**32:
        raise Refusal("length limit must be an unsigned i32")
    if len(raw) > 65536:
        raise Refusal("module exceeds 65536 bytes")
    if subprocess.run(["wasm-validate", "-"], input=raw, timeout=5).returncode:
        raise Refusal("Wasm validation failed")
    if hint is None:
        hint = suggest(raw, limit)
    if type(hint["budget"]) is not int or not 0 < hint["budget"] < 2**32:
        raise Refusal("expected a positive instruction ceiling below 2^32")
    text = proof(raw, limit, hint)
    kernel(text)
    return {"sha256": sha256(raw).hexdigest(), "export": "run", "limit": limit,
            "instructions": hint["budget"]}, text


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("wasm", type=Path)
    parser.add_argument("limit", type=int, help="maximum unsigned value of the first argument")
    parser.add_argument("--hint", type=Path, help="use a saved JSON proposal instead of searching")
    parser.add_argument("--proof", type=Path, help="save the proof as a new Lean file")
    args = parser.parse_args()
    try:
        with args.wasm.open("rb") as src:
            data = src.read(65537)
        proposal = json.loads(args.hint.read_text()) if args.hint else None
        build()
        result, source = check(data, args.limit, proposal)
        if args.proof:
            with args.proof.open("x") as out:
                out.write(source)
        print(json.dumps(result))
    except (Refusal, subprocess.SubprocessError, OSError, ValueError, KeyError,
            TypeError, RecursionError) as error:
        sys.exit(f"refused, {error}")
