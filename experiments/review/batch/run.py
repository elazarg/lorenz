"""Run the compiled worker against its independent model when Node is available."""
import os
from pathlib import Path
import shutil
import subprocess

ROOT = Path(__file__).resolve().parents[3]


def main():
    node = shutil.which("node")
    if not node:
        print("Skipping batch worker because Node is unavailable")
        return
    env = dict(os.environ, LORENZ=str(ROOT / ".lake/build/bin/lorenz"))
    for script in ("check.mjs", "retained.mjs"):
        subprocess.run([node, Path(__file__).with_name(script)], env=env, cwd=ROOT,
                       check=True, timeout=120)


if __name__ == "__main__":
    main()
