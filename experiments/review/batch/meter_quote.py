"""Trace two certified word implementations of the same eight-field quote."""
from pathlib import Path
import json
import os
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "experiments" / "compiler"))
from machine import Machine

CLI = os.environ.get("LORENZ", ".lake/build/bin/lorenz")
SOURCE = "examples/compiler/batch-quote.lorlib"


def build(folder, label, *caps):
    module = folder / f"{label}.wasm"
    for mode in ("compile", "certify"):
        submit = caps if mode == "compile" else ()
        subprocess.run([CLI, mode, SOURCE, module, "--word", "quote", "--sweep", "axis", "8",
                        *submit], cwd=ROOT, check=True, timeout=30)
    return Machine(module)


def prices():
    # Use the installed worker to expose any host argument or field-order drift.
    result = subprocess.check_output(["node", "--input-type=module", "-e", """
        import {quoteBatch} from './experiments/review/batch/budget.mjs'
        const examples = []
        for (const [i,provider] of ['rows','fast','original'].entries())
          for (const b of [0,1,2,12,511,512,513,2560,2561,13104])
            for (const d of [0,3,3328,4095,4096]) {
              const {source:s, owner:o, calls, guestOps} = quoteBatch(b,d,provider)
              examples.push([i,b,d,[s.steps,s.cells,s.frames,o.steps,o.cells,o.frames,calls,guestOps]])
            }
        console.log(JSON.stringify(examples))
    """], cwd=ROOT, timeout=30, env=dict(os.environ, LORENZ=CLI))
    return json.loads(result)


def measure(machine, key, b, d, expected):
    runs = [machine.run([key, b, d, axis]) for axis in range(8)]
    assert [v for v, _ in runs] == expected
    assert all(cost.ops <= machine.structural.ops for _, cost in runs)
    return sum(cost.ops for _, cost in runs)


def main():
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        default = build(folder, "default")
        swept = build(folder, "swept", "--min", "request-ops")
        cases = prices()
        print("provider wire audit default swept")
        for key, b, d, expected in cases:
            a = measure(default, key, b, d, expected)
            z = measure(swept, key, b, d, expected)
            assert a <= 830 and z <= 576
            if (b, d) in ((0, 0), (12, 3), (13104, 0)):
                print(key, b, d, a, z)
        print(f"WABT disassembly agrees with Node on {len(cases)} complete quotes per build")


if __name__ == "__main__":
    main()
