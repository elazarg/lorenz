"""Search offline LLVM AMDGPU proposals under a Lorenz map contract.

Only 'lorenz gpu --certify' can admit an image. LLVM's metadata, source-level
checks and 'lorenz gpu --inspect' are individually insufficient.
"""
import argparse
from dataclasses import dataclass
from functools import cache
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
SCHEDULERS = ("gcn-iterative-ilp", "gcn-iterative-minreg")


@dataclass(frozen=True)
class Candidate:
    mode: str
    path: Path
    generated: amdgpu.Report
    costs: dict[str, int]
    receipt: str

    def rank(self, goal):
        first = self.costs[goal]
        if goal == "resident_groups":
            first = -first
        return (first, *(self.costs[key] for key in COSTS if key != goal))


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
    if not lines or lines[0] != "certified native map":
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
    if args.profile is not None:
        # Only Lorenz knows the supplied capacities, granules and launch bound.
        counts = re.findall(r"^profile resident_groups=(\d+)$", receipt, re.MULTILINE)
        if len(counts) != 1 or int(counts[0]) < 1:
            raise ValueError("expected one certified resident group count")
        costs["resident_groups"] = int(counts[0])
    return costs, receipt


def plans(modes, schedules):
    for mode in dict.fromkeys(modes or DEFAULT_MODES):
        yield mode, None
        if schedules and mode != "O0":
            for scheduler in SCHEDULERS:
                yield mode, scheduler


def scheduled(bitcode, mode, scheduler, path):
    """Compile one alternative in the solver's private staging directory."""
    obj = path.with_suffix(".o")
    amdgpu._run("llc-21", f"-{mode}", "-filetype=obj", f"-mcpu={amdgpu.CPU}",
                f"-misched={scheduler}", "-o", str(obj), "-", data=bitcode)
    image = amdgpu._run("ld.lld-21", "-shared", "--no-undefined", "-o", "-", str(obj))
    with path.open("xb") as output:
        output.write(image)
    return amdgpu.report(path)


def solve(args):
    goal = args.max or args.min
    if goal == "resident_groups" and args.profile is None:
        raise ValueError("--max resident_groups requires --profile")
    if os.path.lexists(args.output):
        raise ValueError(f"output '{args.output}' exists, choose a new file")
    request = check(args)
    arity, items, threads = shape(request, args.name)
    word = llvm_word.lower_word(args.source, args.name, lorenz=args.lorenz)
    if arity != word.arity:
        raise ValueError("the Lorenz map and the word function have different arities")

    @cache
    def optimized(mode):
        # Share a single opt result between the experimental schedulers.
        ir = amdgpu.kernel_ir(word, items, threads)
        return amdgpu._run("opt-21", f"-mcpu={amdgpu.CPU}",
                           f"-passes=always-inline,default<{mode}>,globaldce",
                           "-o", "-", "-", data=ir.encode())

    trials, valid = [], []
    # A private staging directory on the destination filesystem lets a
    # single link publish exactly the certified inode without overwriting.
    with TemporaryDirectory(dir=args.output.parent, prefix=".gpu-") as work:
        for mode, scheduler in plans(args.mode, args.schedules):
            label = f"{mode}-{scheduler}" if scheduler else mode
            path = Path(work) / (label + ".hsaco")
            try:
                if scheduler:
                    generated = scheduled(optimized(mode), mode, scheduler, path)
                    if (generated.arity, generated.threads, generated.wave) != (arity, threads, 64):
                        raise ValueError("unexpected gfx90a kernel ABI")
                else:
                    generated = amdgpu.build(word.wasm, items, threads, path, mode=mode)
            except ValueError as error:
                trials.append(f"{label} build failed " + " ".join(str(error).split()))
                continue
            try:
                costs, receipt = certify(args, path, request, generated)
            except ValueError as error:
                trials.append(f"{label} rejected (LLVM reports {generated.vgprs} VGPRs) "
                              + " ".join(str(error).split()))
                continue
            valid.append(Candidate(label, path, generated, costs, receipt))
            trials.append(f"{label} fits " + " ".join(f"{k}={v}" for k, v in costs.items()))
        if not valid:
            raise ValueError("\n".join([*trials, "no certified GPU candidate fits"]))
        best = min(valid, key=lambda candidate: candidate.rank(goal))
        # The request, profile or any imported helper can change between
        # compiler invocations. Recheck the winner against the live source.
        if check(args) != request:
            raise ValueError("GPU request changed during search")
        # A changed profile can affect a losing candidate's rank while the
        # winner's own count stays fixed. Recheck all counts used to compare
        # residency, leaving the winner until immediately before publication.
        others = [c for c in valid if c is not best] if goal == "resident_groups" else []
        for candidate in [*others, best]:
            _, final = certify(args, candidate.path, request, candidate.generated)
            if final != candidate.receipt:
                raise ValueError("GPU certificate changed during search")
        os.link(best.path, args.output)
    return "\n".join([*trials, f"selected {best.mode} by {goal}", best.receipt])


def main():
    p = argparse.ArgumentParser(description="Build and certify a Lorenz GPU map for gfx90a.",
                                allow_abbrev=False)
    p.add_argument("source", type=Path, metavar="FILE")
    p.add_argument("name", metavar="FN")
    p.add_argument("output", type=Path, metavar="NEW.hsaco")
    p.add_argument("--profile", type=Path, help="allocation profile checked by Lorenz")
    objective = p.add_mutually_exclusive_group()
    objective.add_argument("--min", choices=COSTS, default=COSTS[0],
                           help="minimize one certified cost (default code_bytes)")
    objective.add_argument("--max", choices=("resident_groups",),
                           help="maximize certified residency under --profile")
    p.add_argument("--mode", action="append", choices=amdgpu.MODES,
                   help="try this LLVM level, repeat to compare (default O1, O2, O3)")
    p.add_argument("--schedules", action="store_true",
                   help="also try LLVM's iterative ILP and minimum-register schedulers at O1–O3")
    p.add_argument("--lorenz", default=llvm_word.LORENZ, help="Lorenz executable")
    try:
        print(solve(p.parse_args()))
        return 0
    except (ValueError, OSError) as e:
        print(e, file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
