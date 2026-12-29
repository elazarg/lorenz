"""End-to-end offline GPU solver tests. Run after lake build with LLVM 21."""
import os
from pathlib import Path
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


def change_instruction(path, fn, old, new):
    # A nearby constant leaves the ELF layout and resource report intact.
    image = path.read_bytes()
    src, dst = old.to_bytes(4, "little"), new.to_bytes(4, "little")
    assert image.count(src) == 1
    changed = path.with_suffix(".changed.hsaco")
    changed.write_bytes(image.replace(src, dst))
    args = [LORENZ, "gpu", MAPS, fn]
    ok = subprocess.check_output([*args, "--inspect", changed], text=True, timeout=30)
    assert "instructions unchecked" in ok
    rv = subprocess.run([*args, "--certify", changed], capture_output=True, timeout=30)
    assert rv.returncode == 1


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


def fail_closed(root):
    dest = root / "unverified.hsaco"
    src = root / "source.lorlib"
    src.write_text("fn calc(word x) returns word steps infer { return x * 3 + 7; }\n"
                   "gpu calc { items 1001; threads 128; }")
    args = SimpleNamespace(lorenz=LORENZ, source=src, name="calc", output=dest,
                           mode=["O2"], min="vgprs", profile=None)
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
    """Survey the native proof fragment independently of the three examples."""
    terms = [
        "x", "x + 7", "x - 7", "-x", "~x", "x * 3 + 7", "x * 5", "x & 15",
        "x | 15", "x ^ 15", "x >> 4", "x << 3", "x >> (y & 31)", "x >> y",
        "x << y", "x + y", "x - y", "x * y", "x & y", "x | y", "x ^ y", "y - x",
        "min(x,y)", "max(x,y)", "x < y", "(x * 3 + 7) ^ (y & 31)", "x / 8", "x % 16",
        "(x & 3) | (x & 12)", "x + 2147483643",
    ]
    src = root / "survey.lorlib"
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
                p = subprocess.run([LORENZ, "gpu", src, key, "--certify", obj], text=True,
                                   capture_output=True, timeout=30)
                assert p.returncode in (0, 1), (expr, mode, p.stderr)
                if not p.returncode:
                    assert p.stdout.startswith("certified")
                    accepted.append(mode)
            print(f"items={items} expr={expr!r} certified={','.join(accepted) or '-'}")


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
        allocation(root)
        fail_closed(root)
        if "--kernel" in sys.argv:
            kernel(root)
        if "--coverage" in sys.argv:
            coverage(root)
    print("GPU solver passed native checks, cap tradeoffs and stale-source tests")


if __name__ == "__main__":
    main()
