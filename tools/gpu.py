"""Search offline LLVM AMDGPU proposals under a Lorenz map contract.

Only 'lorenz gpu --certify' can admit an image. LLVM's metadata, source-level
checks and 'lorenz gpu --inspect' are individually insufficient.
"""
import argparse
from dataclasses import dataclass
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

if __package__:
    from . import amdgpu, llvm_word
else:
    import amdgpu
    import llvm_word


COSTS = ("code_bytes", "vgprs", "sgprs", "group_bytes", "private_bytes",
         "vgpr_spills", "sgpr_spills")
DEFAULT_MODES = ("O1", "O2", "O3")


@dataclass(frozen=True)
class Candidate:
    mode: str
    path: Path
    generated: amdgpu.Report
    costs: dict[str, int]
    receipt: str

    def rank(self, goal):
        return (self.costs[goal], *(self.costs[key] for key in COSTS))


def check(args, *flags):
    cmd = [args.lorenz, "gpu", args.source, args.name, *flags]
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=30)
    except subprocess.TimeoutExpired as e:
        raise ValueError("Lorenz GPU check timed out") from e
    if p.returncode or p.stderr:
        raise ValueError(p.stderr.strip() or "Lorenz GPU check failed")
    return p.stdout.strip()


def shape(request, name):
    first = request.partition("\n")[0]
    match = re.fullmatch(rf"gpu {re.escape(name)} inputs=(\d+) items=(\d+) threads=(\d+) "
                         r"groups=\d+ idle=\d+", first)
    if not match:
        raise ValueError("expected a GPU map request from Lorenz")
    return tuple(map(int, match.groups()))


def certify(args, path, request, generated):
    flags = [] if args.profile is None else ["--profile", args.profile]
    receipt = check(args, "--certify", path, *flags)
    lines = receipt.splitlines()
    if not lines or lines[0].split()[:1] != ["certified"]:
        raise ValueError("expected a native certificate from Lorenz")
    if not all(line in lines for line in request.splitlines()[:2]):
        raise ValueError("GPU request or source price changed during search")
    bills = [line for line in lines if line.startswith(f"gfx90a {args.name} ")]
    if len(bills) != 1:
        raise ValueError("expected one certified machine bill")
    costs = {}
    for key in COSTS:
        matches = re.findall(rf"\b{key}=(\d+)\b", bills[0])
        if len(matches) != 1 or int(matches[0]) != getattr(generated, key):
            raise ValueError(f"Lorenz and LLVM disagree on {key}")
        costs[key] = int(matches[0])
    return costs, receipt


def solve(args):
    if os.path.lexists(args.output):
        raise ValueError(f"output '{args.output}' exists, choose a new file")
    request = check(args)
    arity, items, threads = shape(request, args.name)
    word = llvm_word.lower_word(args.source, args.name, lorenz=args.lorenz)
    if arity != word.arity:
        raise ValueError("the Lorenz map and the word function have different arities")
    trials, valid = [], []
    # A private staging directory on the destination filesystem lets a
    # single link publish exactly the certified inode without overwriting.
    with TemporaryDirectory(dir=args.output.parent, prefix=".gpu-") as work:
        for mode in dict.fromkeys(args.mode or DEFAULT_MODES):
            path = Path(work) / (mode + ".hsaco")
            try:
                generated = amdgpu.build(word.wasm, items, threads, path, mode=mode)
                costs, receipt = certify(args, path, request, generated)
            except ValueError as error:
                trials.append(f"{mode} rejected " + " ".join(str(error).split()))
                continue
            valid.append(Candidate(mode, path, generated, costs, receipt))
            trials.append(f"{mode} fits " + " ".join(f"{k}={v}" for k, v in costs.items()))
        if not valid:
            raise ValueError("\n".join([*trials, "no certified GPU candidate fits"]))
        best = min(valid, key=lambda candidate: candidate.rank(args.min))
        # The request, profile or any imported helper can change between
        # compiler invocations. Recheck the winner against the live source.
        if check(args) != request:
            raise ValueError("GPU request changed during search")
        _, final = certify(args, best.path, request, best.generated)
        if final != best.receipt:
            raise ValueError("GPU certificate changed during search")
        os.link(best.path, args.output)
    return "\n".join([*trials, f"selected {best.mode} by {args.min}", final])


def main():
    p = argparse.ArgumentParser(description="Build and certify a Lorenz GPU map for gfx90a.",
                                allow_abbrev=False)
    p.add_argument("source", type=Path, metavar="FILE")
    p.add_argument("name", metavar="FN")
    p.add_argument("output", type=Path, metavar="NEW.hsaco")
    p.add_argument("--profile", type=Path, help="allocation profile checked by Lorenz")
    p.add_argument("--min", choices=COSTS, default=COSTS[0], help="rank certified candidates")
    p.add_argument("--mode", action="append", choices=amdgpu.MODES,
                   help="try this LLVM level, repeat to compare (default O1, O2, O3)")
    p.add_argument("--lorenz", default=llvm_word.LORENZ, help="Lorenz executable")
    try:
        print(solve(p.parse_args()))
        return 0
    except (ValueError, OSError) as e:
        print(e, file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
