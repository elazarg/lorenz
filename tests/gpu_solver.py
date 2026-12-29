"""End-to-end offline GPU solver tests. Run after lake build with LLVM 21."""
import os
from pathlib import Path
import re
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory
from types import SimpleNamespace
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from tools import gpu

LORENZ = Path(".lake/build/bin/lorenz")
MAPS = Path("examples/compiler/maps.lorlib")
PROFILE = Path("examples/compiler/small.profile")
WEEK = Path("examples/compiler/prior-week.lorlib")


def invoke(fn, out, *flags, source=MAPS, error=None, status=1):
    before = out.read_bytes() if out.exists() else None
    cmd = [sys.executable, "-B", "tools/gpu.py", source, fn, out, *flags]
    p = subprocess.run(cmd, text=True, capture_output=True, timeout=90)
    assert not list(out.parent.glob(".gpu-*")), "solver left a staging directory"
    if error:
        assert p.returncode == status and error in p.stderr, (cmd, p.stdout, p.stderr)
        if before is None:
            assert not out.exists()
        else:
            assert out.read_bytes() == before
        return p.stderr
    assert p.returncode == 0 and not p.stderr, (cmd, p.stderr)
    assert out.read_bytes().startswith(b"\x7fELF")
    profile = ["--profile", flags[flags.index("--profile") + 1]] if "--profile" in flags else []
    receipt = subprocess.check_output([LORENZ, "gpu", source, fn, "--certify", out, *profile],
                                      text=True, timeout=30)
    assert receipt.startswith("certified") and p.stdout.endswith(receipt)
    return p.stdout


def replace_word(image, old, new):
    src, dst = old.to_bytes(4, "little"), new.to_bytes(4, "little")
    assert image.count(src) == 1
    return image.replace(src, dst)


def rejected_image(changed, image, fn, *, source=MAPS, reason=None):
    changed.write_bytes(image)
    args = [LORENZ, "gpu", source, fn]
    ok = subprocess.check_output([*args, "--inspect", changed], text=True, timeout=30)
    assert "instructions unchecked" in ok
    rv = subprocess.run([*args, "--certify", changed], capture_output=True, text=True, timeout=30)
    assert rv.returncode == 1
    assert reason is None or reason in rv.stderr, rv.stderr


def change_instruction(path, fn, old, new):
    # A nearby constant leaves the ELF layout and resource report intact.
    rejected_image(path.with_suffix(".changed.hsaco"), replace_word(path.read_bytes(), old, new), fn)


def linked_registers(root):
    src = root / "registers.lorlib"
    src.write_text("fn calc(word x) returns word steps infer { return x * 3 + 7; }\n"
                   "gpu calc { items 1001; threads 128; }")
    obj = root / "five.hsaco"
    result = invoke("calc", obj, "--mode", "O1", source=src)
    assert "vgprs=5" in result
    data = obj.read_bytes()
    # Move the MAD result from v[2:3] to v[3:4] and store its new low
    # word. Both registers fit the bill, but gfx90a requires an even pair.
    odd = replace_word(data, 0xD1E80002, 0xD1E80003)
    odd = replace_word(odd, 0x007F0200, 0x007F0300)
    rejected_image(root / "odd.hsaco", odd, "calc", source=src, reason="unaligned VGPR pair")
    # In the accepted ELF layout, section 12 is .symtab and symbol 5
    # is run.uses_vcc. Keep the instructions and their vector count.
    sections, = struct.unpack_from("<Q", data, 40)
    symbols, = struct.unpack_from("<Q", data, sections + 12 * 64 + 24)
    flag = symbols + 5 * 24 + 8
    assert data[flag] == 1
    no_vcc = data[:flag] + b"\0" + data[flag + 1:]
    rejected_image(root / "no-vcc.hsaco", no_vcc, "calc", source=src,
                   reason="native instruction footprint or ABI")


def search(root):
    dst, missing = root / "triple.hsaco", root / "missing.hsaco"
    text = invoke("triplePlus", dst)
    assert "O1 rejected" in text and "vgprs=5 exceeds 4" in text
    assert "selected O2 by code_bytes" in text and "lorenz_steps<=6006" in text
    command = [LORENZ, "gpu", MAPS, "triplePlus"]
    suggestion = subprocess.check_output([*command, "--certify", dst, "--suggest"], text=True)
    assert suggestion.endswith("ensures result == ((x * 3) + 7)\n")
    denied = subprocess.run([*command, "--inspect", dst, "--suggest"], text=True, capture_output=True)
    assert denied.returncode == 1 and "requires --certify" in denied.stderr
    # Change the tail guard from 1001 active lanes to 1002.
    change_instruction(dst, "triplePlus", 0xB00003E9, 0xB00003EA)
    invoke("triplePlus", dst, "--mode", "O2", error="exists")
    invoke("triplePlus", missing, "--mode", "O1", error="no certified GPU candidate")
    invoke("triplePlus", missing, "--min", "latency", error="invalid choice", status=2)
    invoke("unknown", missing, error="no GPU request")
    text = invoke("shiftWord", root / "shift.hsaco", "--mode", "O2", "--mode", "O1")
    assert "O2 rejected" in text and "sgprs=12 exceeds 11" in text
    assert "selected O1" in text and "read_bytes=8008" in text
    # Shift by 32 now reaches the masked machine operation.
    change_instruction(root / "shift.hsaco", "shiftWord", 0x7D9804A0, 0x7D9804A1)

    # Relax a single cap. The remaining contract now admits two distinct
    # resource tradeoffs for the same source and launch.
    local = root / "maps.lorlib"
    local.write_text(MAPS.read_text().replace("sgprs <= 11;\n  code_bytes <= 140;",
                                               "sgprs <= 12;\n  code_bytes <= 140;"))
    (root / "fields.lorlib").write_bytes((MAPS.parent / "fields.lorlib").read_bytes())
    a, b = root / "registers.hsaco", root / "size.hsaco"
    small = invoke("shiftWord", b, "--min", "code_bytes", source=local)
    few = invoke("shiftWord", a, "--min", "sgprs", source=local)
    assert "selected O1 by sgprs" in few and "selected O2 by code_bytes" in small
    assert a.read_bytes() != b.read_bytes()


def allocation(root):
    missing, lane = root / "missing.hsaco", root / "lane.hsaco"
    invoke("lane", missing, "--mode", "O2", error="requires a device --profile")
    weak = root / "weak.profile"
    weak.write_text(PROFILE.read_text().replace("vgpr_slots 4096;", "vgpr_slots 4095;"))
    invoke("lane", missing, "--profile", weak, "--mode", "O2", error="fits 3 resident groups")
    won = invoke("lane", lane, "--profile", PROFILE, "--mode", "O2")
    assert "profile resident_groups=4" in won and "vgpr_slots=1024" in won

    # A different map can fit the very same ABI and budget.
    args = [LORENZ, "gpu", MAPS, "triplePlus"]
    ok = subprocess.check_output([*args, "--inspect", lane], text=True, timeout=30)
    assert "instructions unchecked" in ok
    bad = subprocess.run([*args, "--certify", lane], capture_output=True, timeout=30)
    assert bad.returncode == 1


def scheduling(root):
    missing = root / "missing.hsaco"
    ordinary = invoke("priorWeek", missing, "--profile", PROFILE, source=WEEK,
                      error="no certified GPU candidate")
    assert ordinary.count("profile fits 2 resident groups, need 4") == 3
    assert "iterative" not in ordinary
    flags = ("--mode", "O2", "--schedules", "--profile", PROFILE)
    out = root / "week.hsaco"
    result = invoke("priorWeek", out, *flags, "--min", "vgprs", source=WEEK)
    assert "O2-gcn-iterative-minreg rejected (LLVM reports 5 VGPRs)" in result
    assert "unsupported gfx90a code" in result
    assert "selected O2-gcn-iterative-ilp by vgprs" in result
    assert "vgprs=6 sgprs=11" in result and "profile resident_groups=4" in result
    assert "vgpr_slots=1024" in result

    # Relax only the requested minimum. The profile stays the same. Both
    # ordinary O2 and iterative ILP now fit, with different rounded costs.
    loose = root / "week.lorlib"
    loose.write_text(WEEK.read_text().replace("resident_groups >= 4;", "resident_groups >= 1;"))
    goal = ("--max", "resident_groups")
    invoke("priorWeek", missing, *goal, source=loose, error="requires --profile")
    invoke("priorWeek", missing, *flags, *goal, "--min", "code_bytes", source=loose,
           error="not allowed with argument", status=2)
    winner = root / "winner.hsaco"
    rank = invoke("priorWeek", winner, *flags, *goal, source=loose)
    assert re.search(r"^O2 fits .* resident_groups=2$", rank, re.M)
    assert re.search(r"^O2-gcn-iterative-ilp fits .* resident_groups=4$", rank, re.M)
    assert "selected O2-gcn-iterative-ilp by resident_groups" in rank
    assert out.read_bytes() == winner.read_bytes()

    # Only the losing report changes between the original and final checks.
    # Publishing the winner based on incomparable counts must fail.
    profile = root / "changing.profile"
    profile.write_text(PROFILE.read_text().replace("vgpr_slots 4096;", "vgpr_slots 2048;"))
    args = SimpleNamespace(lorenz=LORENZ, source=loose, name="priorWeek", output=missing,
                           mode=["O2"], min="code_bytes", max="resident_groups",
                           schedules=True, profile=profile)
    check = gpu.check

    def changed(args, *flags):
        receipt = check(args, *flags)
        if flags and flags[0] == "--certify":
            profile.write_text(PROFILE.read_text())
        return receipt

    with patch.object(gpu, "check", changed):
        try:
            gpu.solve(args)
        except ValueError as e:
            assert "certificate changed during search" in str(e)
        else:
            raise AssertionError("ranked stale residency data")
    assert not missing.exists()


def fail_closed(root):
    dest = root / "unverified.hsaco"
    src = root / "source.lorlib"
    src.write_text("fn calc(word x) returns word steps infer { return x * 3 + 7; }\n"
                   "gpu calc { items 1001; threads 128; }")
    args = SimpleNamespace(lorenz=LORENZ, source=src, name="calc", output=dest,
                           mode=["O2"], min="vgprs", max=None, schedules=False, profile=None)
    check = gpu.check

    def inspect_only(args, *flags):
        if flags and flags[0] == "--certify":
            return check(args, "--inspect", *flags[1:])
        return check(args, *flags)

    # Invalidate a provisional winner while preserving its shape and price.
    def changed(args, *flags):
        result = check(args, *flags)
        if flags and flags[0] == "--certify":
            src.write_text(src.read_text().replace("3 + 7", "3 + 6"))
        return result

    for checker in [inspect_only, changed]:
        with patch.object(gpu, "check", checker):
            try:
                gpu.solve(args)
            except ValueError as e:
                if checker is inspect_only:
                    assert "expected a native certificate" in str(e)
                else:
                    assert "3 + 6" in src.read_text()
            else:
                raise AssertionError("accepted an unchecked or stale implementation")
            assert not dest.exists()


def coverage(root):
    """Return built and certified counts so replay can still see all proposals."""
    terms = [
        "x", "x + 7", "x - 7", "-x", "~x", "x * 3 + 7", "x * 5", "x & 15",
        "x | 15", "x ^ 15", "x >> 4", "x << 3", "x >> (y & 31)", "x >> y",
        "x << y", "x + y", "x - y", "x * y", "x & y", "x | y", "x ^ y", "y - x",
        "min(x,y)", "max(x,y)", "x < y", "(x * 3 + 7) ^ (y & 31)", "x / 8", "x % 16",
        "(x & 3) | (x & 12)", "x + 2147483643",
    ]
    src = root / "survey.lorlib"
    built = certified = 0
    helpers = []
    for i, expr in enumerate(terms):
        args = "word x, word y" if "y" in expr else "word x"
        helpers.append(f"fn f{i}({args}) returns word steps infer {{ return {expr}; }}")
    for items in [1001, 1024]:
        maps = [f"gpu f{i} {{ items {items}; threads 128; }}" for i in range(len(terms))]
        src.write_text("\n".join(helpers + maps))
        for i, expr in enumerate(terms):
            key = f"f{i}"
            word = gpu.llvm_word.lower_word(src, key)
            accepted = []
            for mode in ["O1", "O2"]:
                obj = root / f"{key}-{items}-{mode}.hsaco"
                gpu.amdgpu.build(word.wasm, items, 128, obj, mode=mode)
                built += 1
                p = subprocess.run([LORENZ, "gpu", src, key, "--certify", obj], text=True,
                                   capture_output=True, timeout=30)
                assert p.returncode in (0, 1), (expr, mode, p.stderr)
                if not p.returncode:
                    assert p.stdout.startswith("certified")
                    accepted.append(mode)
                    certified += 1
                else:
                    print(f"{obj.name} built but uncertified: {p.stderr.strip()}")
            print(f"items={items} expr={expr!r} certified={','.join(accepted) or '-'}")
    print(f"GPU coverage built {built} objects and certified {certified}")
    return built, certified


def check_coverage(root):
    counts = coverage(root)
    tools = ["opt-21", "llc-21", "ld.lld-21", "llvm-readelf-21"]
    versions = [subprocess.check_output([tool, "--version"], text=True, timeout=10).splitlines()[0]
                for tool in tools]
    if all(re.search(r"\b21\.1\.8\b", version) for version in versions):
        if counts != (120, 120):
            raise AssertionError(f"LLVM 21.1.8 regression, expected 120 builds and certificates, got {counts}")
    else:
        print("Coverage measured outside the LLVM 21.1.8 reference toolchain")


def kernel(root):
    """Specialize the closed Lean proof to the complete linked code object."""
    image = root / "triple.hsaco"
    cmd = ["lake", "env", "lean"]
    subprocess.run([*cmd, "--root=tests", "-o", root / "GpuProof.olean", "tests/GpuProof.lean"],
                   check=True, timeout=90)
    env = dict(os.environ, LORENZ_TEST_HSACO=str(image), LEAN_PATH=str(root))
    subprocess.run([*cmd, "-s32000", "tests/GpuImage.lean"], check=True, timeout=180, env=env)
    print(f"Lean checked the complete {image.stat().st_size}-byte triplePlus image")


def main():
    with TemporaryDirectory() as name:
        root = Path(name)
        search(root)
        linked_registers(root)
        allocation(root)
        scheduling(root)
        fail_closed(root)
        if "--kernel" in sys.argv:
            kernel(root)
        if "--coverage" in sys.argv:
            check_coverage(root)
    print("GPU solver passed native checks, cap tradeoffs and stale-source tests")


if __name__ == "__main__":
    main()
