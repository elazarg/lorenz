"""Replay first designs, first suppliers and final pairs on a clean release.

Review submitted booking.mjs files before use. They execute under Node.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from shutil import copyfile
from subprocess import run
from tempfile import TemporaryDirectory
import tarfile


HERE = Path(__file__).resolve().parent
PIN = "e837dd6528658ff334971bd2d864ba7aa7f510997c3f2af787b728d5faa818ea"
DESIGN = ("client.lor", "bins.lorlib", "booking.mjs")


def submissions(root, phase):
    design = root / "design"
    supplier = root / "supply"
    if phase == "design":
        return {name: design / "first" / name for name in DESIGN}
    return {**{name: design / name for name in DESIGN},
            "swap.lorlib": supplier / ("first" if phase == "supply" else "") / "swap.lorlib"}


def check(archive, files):
    for name, source in files.items():
        if not source.is_file():
            return {"pass": False, "failures": [{"stage": "missing", "reason": name}]}
    with TemporaryDirectory() as tmp:
        with tarfile.open(archive) as bundle:
            bundle.extractall(tmp, filter="data")
        dest, = Path(tmp).iterdir()
        for name, source in files.items():
            copyfile(source, dest / name)
        proc = run(["node", HERE / "check.mjs", dest], text=True, capture_output=True, timeout=240)
        if proc.returncode not in (0, 1) or not proc.stdout:
            raise RuntimeError(proc.stderr)
        result = json.loads(proc.stdout)
        assert result["pass"] == (proc.returncode == 0)
        return result


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("archive", type=Path)
    args.add_argument("--pairs", type=int, nargs="+", default=range(1, 9), choices=range(1, 9))
    args.add_argument("--phases", nargs="+", choices=("design", "supply", "final"),
                      default=("design", "supply", "final"))
    args.add_argument("--attempts", type=Path, default=HERE / "attempts")
    args.add_argument("--rebuild", action="store_true", help="allow a different, explicitly identified archive")
    options = args.parse_args()
    digest = sha256(options.archive.read_bytes()).hexdigest()
    if not options.rebuild and digest != PIN:
        args.error("archive differs from the pinned download, use --rebuild to label a separate run")
    for pair in options.pairs:
        for phase in options.phases:
            files = submissions(options.attempts / str(pair), phase)
            result = check(options.archive, files)
            print(json.dumps(dict(pair=pair, phase=phase, sha256=digest, **result)), flush=True)


if __name__ == "__main__":
    main()
