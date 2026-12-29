"""Measure gfx90a validation coverage and allocation differences within each job."""

from argparse import ArgumentParser
from collections import Counter
from dataclasses import dataclass
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
from unittest.mock import patch
import ast
import re
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from tools import amdgpu, gpu, llvm_word
from experiments.compiler import gfx90a

PROFILE = ROOT / "examples/compiler/small.profile"
MODES = ("O1", "O2", "O3")
ITEMS, THREADS = 1001, 128

# Fixed before the first run. One expression and one launch per question.
HOLDOUT = {
    "pageCount": "(x >> 12) + ((x & 4095) != 0)",
    "rowMajor": "(y << 10) + x",
    "ringDistance": "min(x - y, y - x)",
    "excess": "x - min(x,y)",
    "mix8": "(3 * (x & 255) + (y & 255)) >> 2",
    "milliStamp": "1000 * x + y",
    "cleared": "(x ^ y) & x",
    "dilate": "(x << 1) | x | (x >> 1)",
}

# Twenty earlier exploratory expressions, including both spellings of abs(x-y).
EXTRA = {
    "highByte": "(x >> 16) & 255",
    "swap16": "(x >> 16) | (x << 16)",
    "round16": "(x + 15) & 4294967280",
    "flipBit": "x ^ (1 << y)",
    "redGreen": "((x & 255) << 8) | (y & 255)",
    "isZero": "x == 0",
    "compareEq": "x == y",
    "incSaturate": "min(x, 4294967294) + 1",
    "diffAbs": "max(x,y) - min(x,y)",
    "luma": "(77*x + 150*y + 128) >> 8",
    "interpolate": "(x + y) >> 1",
    "mean": "(x & y) + ((x ^ y) >> 1)",
    "blend": "select(x < 128, y, x)",
    "clamp": "min(max(x,16),235)",
    "absDelta": "select(x > y, x - y, y - x)",
    "bucketTen": "x / 10",
    "digitTen": "x % 10",
    "roundDown": "(x / y) * y",
    "extract": "(x >> (y & 31)) & 1",
    "rotate": "(x >> 7) | (x << 25)",
}


def expressions(terms):
    lines = []
    for name, term in terms.items():
        params = "word x, word y" if re.search(r"\by\b", term) else "word x"
        lines.append(f"fn {name}({params}) returns word steps infer {{ return {term}; }}")
    return "\n".join(lines)


def survey():
    # Read the original fixture without running a test driver or using its CLI.
    tree = ast.parse((ROOT / "tests/gpu_solver.py").read_text())
    terms, = [ast.literal_eval(node.value) for node in ast.walk(tree)
              if isinstance(node, ast.Assign) and ast.unparse(node.targets[0]) == "terms"]
    if len(terms) != 30:
        raise ValueError("The survey denominator changed")
    return expressions({f"f{i}": term for i, term in enumerate(terms)})


def llvm_helpers():
    tree = ast.parse((ROOT / "tests/llvm_word.py").read_text())
    mixed, = [ast.literal_eval(node.args[0]) for node in ast.walk(tree)
              if isinstance(node, ast.Call) and ast.unparse(node.func) == "mixed.write_text"]
    examples = ROOT / "examples"
    sources = [(examples / f"compiler/{name}.lorlib").read_text() for name in ("fields", "affine")]
    sources.extend([(examples / "words.lor").read_text().split("pool {")[0], mixed])
    helpers = "\n".join(line for text in sources for line in text.splitlines()
                        if not line.startswith("export "))
    if len(re.findall(r"\bfn \w+\(", helpers)) != 14:
        raise ValueError("The LLVM word suite denominator changed")
    return helpers


@dataclass
class Proposal:
    mode: str
    status: str
    image: bytes = b""
    raw: tuple = ()       # per-lane VGPRs, per-wave SGPRs, code bytes
    slots: tuple = ()     # per-group VGPR and SGPR slots
    resident: int = 0


def reason(error, src):
    message = str(error).removeprefix(f"{src}: ")
    if not message.startswith(("unsupported gfx90a", "invalid gfx90a", "invalid AMDHSA",
                               "native instruction", "native tail", "inconclusive:",
                               "profile fits 0 resident groups")):
        raise error
    return message


def check(args, request, dest, mode, report):
    # Ask about the instruction stream before introducing the synthetic pool.
    status = "certified"
    try:
        gpu.certify(args, dest, request, report)
    except ValueError as error:
        status = reason(error, args.source)
    row = Proposal(mode, status, dest.read_bytes(),
                   (report.vgprs, report.sgprs, report.code_bytes))
    # For misses, inspection provides a diagnostic allocation only.
    try:
        if status == "certified":
            profiled = SimpleNamespace(**(vars(args) | {"profile": PROFILE}))
            _, text = gpu.certify(profiled, dest, request, report)
        else:
            text = gpu.check(args, "--inspect", dest, "--profile", PROFILE)
    except ValueError as error:
        message = reason(error, args.source)
        if status == "certified" and not message.startswith("profile fits 0"):
            raise
        return row
    groups, vgprs, sgprs = re.search(
        r"profile resident_groups=(\d+)\nper group groups=1 waves=2 "
        r"vgpr_slots=(\d+) sgpr_slots=(\d+)", text).groups()
    row.slots = int(vgprs), int(sgprs)
    row.resident = int(groups)
    return row


def summarize(title, jobs, details):
    rows = [r for candidates in jobs.values() for r in candidates]
    built = [r for r in rows if r.image]
    certified = [r for r in rows if r.status == "certified"]
    valid = {name: [r for r in variants if r.status == "certified" and r.resident]
             for name, variants in jobs.items()}
    misses = [name for name, variants in valid.items() if not variants]
    print(f"{title}  built {len(built)}/{len(rows)}  distinct {len({r.image for r in built})}  "
          f"certified {len(certified)}  profile fits {sum(map(len, valid.values()))}  "
          f"jobs with a witness {len(jobs) - len(misses)}/{len(jobs)}")
    if misses:
        print(f"  without a witness ({len(misses)})", ", ".join(misses))
    for key, label in (("raw", "raw bills"), ("slots", "rounded slots"),
                       ("resident", "resident group counts")):
        changes = sum(len({getattr(r, key) for r in variants}) > 1 for variants in valid.values())
        print(f"  jobs with different {label} among fitting certificates = {changes}")
    counts = Counter((*r.slots, r.resident) for variants in valid.values() for r in variants)
    for (v, s, groups), n in sorted(counts.items()):
        print(f"  {n} certified with {v} VGPR slots, {s} SGPR slots, {groups} resident groups")
    for name, variants in jobs.items():
        if details or len({(r.slots, r.resident) for r in variants if r.slots}) > 1:
            for r in variants:
                print(f"  {name} {r.mode} raw={r.raw} slots={r.slots} "
                      f"resident={r.resident or '-'} {r.status}")


def run(cli, title, helpers, modes, details, items=ITEMS, corpus=None):
    names = re.findall(r"\bfn (\w+)\(", helpers)
    jobs = {}
    with TemporaryDirectory() as temp:
        root = Path(temp)
        src = root / "input.lorlib"
        maps = [f"gpu {name} {{ items {items}; threads {THREADS}; }}" for name in names]
        src.write_text(helpers + "\n" + "\n".join(maps))
        for name in names:
            args = SimpleNamespace(lorenz=cli, source=src, name=name, profile=None)
            request = gpu.check(args)
            word = None if corpus else llvm_word.lower_word(src, name, lorenz=cli)
            jobs[name] = []
            for mode in modes:
                dest = (corpus or root) / f"{name}-{items}-{mode}.hsaco"
                if corpus:
                    report = amdgpu.report(dest)
                else:
                    try:
                        report = amdgpu.build(word.wasm, items, THREADS, dest, mode=mode)
                    except ValueError as error:
                        if str(error).startswith("cannot run"):
                            raise
                        jobs[name].append(Proposal(mode, f"build failed {error}"))
                        continue
                jobs[name].append(check(args, request, dest, mode, report))
    summarize(title, jobs, details)


def register_blocks(image):
    """Read the actual gfx90a descriptor's COMPUTE_PGM_RSRC1 field."""
    dump = amdgpu._run("llvm-readelf-21", "--hex-dump=.rodata", "-", data=image).decode()
    kd = bytes.fromhex("".join(re.findall(r"^0x[0-9a-f]+((?: [0-9a-f]{8}){4})", dump, re.M)))
    if len(kd) != 64:
        raise ValueError("expected a single 64-byte run.kd")
    rsrc1 = int.from_bytes(kd[48:52], "little")
    return (rsrc1 & 63) + 1


def schedules(cli):
    """Vary machine scheduling alone after the ordinary O2 optimizer."""
    name = "priorWeek"
    expr = " ^ ".join(f"(x >> {i})" for i in range(1, 8))

    # One event bit per day. Count bits in each preceding seven-day window.
    def oracle(x):
        return sum((((x >> (i + 1)) & 127).bit_count() % 2) << i for i in range(32))

    rows, stats = [], Counter()
    with TemporaryDirectory() as temp, patch.dict(gfx90a.REFERENCE, {name: oracle}):
        root = Path(temp)
        src = root / "week.lorlib"
        src.write_text(expressions({name: expr}) +
                       f"\ngpu {name} {{ items {ITEMS}; threads {THREADS}; }}\n")
        args = SimpleNamespace(lorenz=cli, source=src, name=name, profile=None)
        request = gpu.check(args)
        word = llvm_word.lower_word(src, name, lorenz=cli)
        for mode in MODES:
            dest = root / f"{mode}.hsaco"
            report = amdgpu.build(word.wasm, ITEMS, THREADS, dest, mode=mode)
            rows.append(check(args, request, dest, mode, report))
        ir = amdgpu.kernel_ir(word, ITEMS, THREADS)
        bc = amdgpu._run("opt-21", "-mcpu=gfx90a", "-passes=always-inline,default<O2>,globaldce",
                         "-o", "-", "-", data=ir.encode())
        for scheduler in ("default", "gcn-iterative-ilp", "gcn-iterative-minreg"):
            obj, dest = root / "run.o", root / "run.hsaco"
            amdgpu._run("llc-21", "-O2", "-filetype=obj", "-mcpu=gfx90a",
                         f"-misched={scheduler}", "-o", str(obj), "-", data=bc)
            amdgpu._run("ld.lld-21", "-shared", "--no-undefined", "-o", str(dest), str(obj))
            if scheduler == "default":
                if dest.read_bytes() != (root / "O2.hsaco").read_bytes():
                    raise ValueError("default scheduling did not reproduce the ordinary O2 object")
                continue
            rows.append(check(args, request, dest, f"O2/{scheduler}", amdgpu.report(dest)))
        for row in rows:
            blocks = register_blocks(row.image)
            if blocks != (row.raw[0] + 7) // 8:
                raise ValueError("descriptor and reported register usage disagree")
            print(f"  priorWeek {row.mode} descriptor VGPR blocks={blocks}")
            # Replay even an uncertified proposal to distinguish the observations.
            gfx90a.replay(row.image, ITEMS, name, stats)
    summarize("scheduling", {name: rows}, True)
    print(f"  replay matched {stats['active']} active lanes and {stats['idle']} idle lanes")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--lorenz", type=Path, default=ROOT / ".lake/build/bin/lorenz")
    parser.add_argument("--corpus", type=Path, help="reuse trusted survey HSACOs from gpu_solver.py")
    parser.add_argument("--details", action="store_true", help="print every proposal and verdict")
    parser.add_argument("--schedule-only", action="store_true", help="only run the priorWeek test")
    args = parser.parse_args()
    cli = args.lorenz.resolve()
    if not args.schedule_only:
        for items in (1001, 1024):
            run(cli, f"survey-{items}", survey(), ("O1", "O2"), args.details, items, args.corpus)
        run(cli, "LLVM words", llvm_helpers(), MODES, args.details)
        run(cli, "exploratory", expressions(EXTRA), MODES, args.details)
        run(cli, "holdout", expressions(HOLDOUT), MODES, args.details)
    schedules(cli)


if __name__ == "__main__":
    main()
