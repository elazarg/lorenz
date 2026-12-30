"""Run the compiled worker against its independent model when Node is available."""
from base64 import b64decode
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "tests"))
from embedded import image


def main():
    node = shutil.which("node")
    if not node:
        print("Skipping batch worker because Node is unavailable")
        return
    env = dict(os.environ, LORENZ=str(ROOT / ".lake/build/bin/lorenz"))
    with TemporaryDirectory() as tmp:
        src = "examples/compiler/batch-quote.lorlib"
        for proof, ops, total, options in [("BatchQuoteBytes", 126, 830, []),
                                          ("BatchQuoteSweep", 130, 576, ["--min", "request-ops"])]:
            price = Path(tmp) / (proof + ".wasm")
            for op in ("compile", "certify"):
                subprocess.run([env["LORENZ"], op, src, price, "--word", "quote", "--sweep", "axis", "8",
                                "--ops", str(ops), "--pages", "0", "--request-ops", str(total),
                                *(options if op == "compile" else [])], cwd=ROOT, check=True, timeout=30)
            assert price.read_bytes() == image(proof), "different quote helper"
        src = "examples/compiler/batch-window.lorlib"
        window = Path(tmp) / "window.wasm"
        for op in ("compile", "certify"):
            subprocess.run([env["LORENZ"], op, src, window, "--word", "ownerCells",
                            "--ops", "96", "--pages", "0"], cwd=ROOT, check=True, timeout=30)
        assert window.read_bytes() == image("BatchWindowBytes"), "different owner grant helper"
    check = Path(__file__).with_name("check.mjs")
    for proof, flags in (("AllowanceBytes", []), ("AllowanceFastBytes", ["--fast"]),
                         ("AllowanceRowsBytes", ["--rows"]), ("AllowanceSlotsBytes", ["--slots"])):
        replay = json.loads(subprocess.check_output(
            [node, check, "--replay", *flags], env=env, cwd=ROOT, timeout=120))
        expected = {"decode": image("VarintBytes", "decoderBytes"),
                    "allowance": image(proof), "append": image("BatchAppendBytes")}
        actual = {stage: b64decode(module["bytes"], validate=True)
                  for stage, module in replay["images"].items()}
        assert actual == expected, f"worker images differ from the deployment with {proof}"
        print("Matched all three batch images to the deployed-byte proofs with", proof)
        subprocess.run([node, check, *flags], env=env, cwd=ROOT, check=True, timeout=120)
    for script in ("retained.mjs", "funded.mjs", "providers.mjs", "replacement.mjs", "installed.mjs",
                   "window.mjs", "slots.mjs", "supplier.mjs"):
        subprocess.run([node, Path(__file__).with_name(script)], env=env, cwd=ROOT,
                       check=True, timeout=120)


if __name__ == "__main__":
    main()
