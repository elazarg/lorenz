"""Offline compiler and executable map checks. No GPU is needed.

Run from the repository root with LLVM 21, LLD 21 and Clang 21 on PATH.
"""
import ctypes
from pathlib import Path
import random
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from tools import amdgpu, llvm_word

FIELDS = Path("examples/compiler/fields.lorlib")
MAX = 2**32 - 1


def reject(f, *args, reason, **opts):
    try:
        f(*args, **opts)
    except ValueError as e:
        assert reason in str(e), str(e)
    else:
        raise AssertionError((f.__name__, reason))


def host_ir(ir):
    """Make the map body callable for one work-item with explicit IDs."""
    lines = []
    for line in ir.splitlines():
        if line.startswith(("target triple", "declare i32 @llvm.amdgcn.", "attributes ", "!0 =")):
            continue
        if "call i32 @llvm.amdgcn." in line:
            continue
        if line.startswith("define amdgpu_kernel void @run("):
            line = line.split(") #0")[0].replace("amdgpu_kernel ", "")
            line += ", i32 %lane, i32 %group) {"
        lines.append(line.replace(" addrspace(1)", ""))
    return "\n".join(lines) + "\n"


def replay(root, word, items, threads, oracle):
    """Check the generated IR's pointer order, indexing, guards and result."""
    grid = amdgpu.groups(items, threads) * threads
    ir = amdgpu.kernel_ir(word, items, threads)
    assert ("icmp ult i32 %i," in ir) == (grid > items)
    path = root / f"map-{items}-{threads}.so"
    subprocess.run(["clang-21", "-x", "ir", "-", "-O2", "-shared", "-fPIC",
                    "-Wno-override-module", "-o", path],
                   input=host_ir(ir), text=True, check=True, timeout=30)
    u32 = ctypes.c_uint32
    ptr = ctypes.POINTER(u32)
    kernel = ctypes.CDLL(str(path)).run
    kernel.restype = None
    kernel.argtypes = [ptr] * (word.arity + 1) + [u32, u32]
    rng = random.Random(0x90A)
    edges = [0, MAX, 1 << 31, 1, 31, 32, 33, 64]
    array = u32 * grid
    inputs = []
    for i in range(word.arity):
        values = edges[i:] + edges[:i] + [rng.getrandbits(32) for _ in range(grid)]
        inputs.append(array(*values[:grid]))
    snapshots = [list(data) for data in inputs]
    canary = 0xF0DEABCD
    output = array(*([canary] * grid))
    order = list(range(grid))
    rng.shuffle(order)
    for linear in order:
        group, lane = divmod(linear, threads)
        kernel(*inputs, output, lane, group)
    assert all(list(data) == original for data, original in zip(inputs, snapshots))
    for i in range(grid):
        expected = oracle(*(xs[i] for xs in snapshots)) if i < items else canary
        assert output[i] == expected, (items, i, output[i], expected)
    return grid


def limits(root, word):
    assert amdgpu.groups(MAX, 1) == MAX
    assert amdgpu.groups(MAX, 3) == MAX // 3
    for n in [0, -1, MAX + 1, 1.5, True]:
        reject(amdgpu.groups, n, 128, reason="items")
    for width in [0, -1, 1025, 0.5, False]:
        reject(amdgpu.groups, 3, width, reason="threads")
    dst = root / "missing.hsaco"
    reject(amdgpu.build, word.wasm, MAX, 1024, dst, reason="grid_size_x")
    reject(amdgpu.build, word.wasm, 1, 1024, dst, mode="Ofast", reason="optimization")
    reject(amdgpu.build, b"", 1, 1024, dst, reason="WebAssembly")
    assert not dst.exists()
    # Check a real linked object near the ABI limit without allocating arrays.
    items = 2**32 - 1025
    ir = amdgpu.kernel_ir(word, items, 1024)
    assert f"icmp ult i32 %i, {items}" in ir and "zext i32 %i to i64" in ir
    facts = amdgpu.build(word.wasm, items, 1024, dst)
    assert facts.threads == 1024 and facts.arity == 1
    original = dst.read_bytes()
    try:
        amdgpu.build(word.wasm, 128, 128, dst)
    except FileExistsError:
        assert dst.read_bytes() == original
    else:
        raise AssertionError("overwrote a previous object")


def measure(root, name, word, items, mode):
    path = root / f"{name}-{items}-{mode}.hsaco"
    r = amdgpu.build(word.wasm, items, 128, path, mode=mode)
    assert r == amdgpu.report(path)
    assert path.read_bytes().startswith(b"\x7fELF") and 0 < r.code_bytes < path.stat().st_size
    assert (r.arity, r.threads, r.wave) == (word.arity, 128, 64)
    assert r.kernarg_bytes >= 8 * (word.arity + 1)
    assert r.group_bytes == 0
    return r


def main():
    count = 0
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        lane = llvm_word.lower_word(FIELDS, "lane")
        limits(root, lane)
        for n in [1024, 1001]:
            results = [measure(root, "lane", lane, n, mode) for mode in amdgpu.MODES]
            baseline, _, opt, _ = results
            assert opt.code_bytes < baseline.code_bytes
            assert opt.vgprs < baseline.vgprs and opt.sgprs < baseline.sgprs
            count += replay(root, lane, n, 128, lambda x: x & 15)
        subprocess.run(["lake", "env", "lean", "--run", "tests/GpuElf.lean",
                        root / "lane-1024-O0.hsaco", root / "lane-1001-O2.hsaco"],
                       check=True, timeout=90)
        local = root / "functions.lorlib"
        local.write_text("fn seven() returns word steps infer { return 7; }\n"
                         "fn triplePlus(word x) returns word steps infer { return x * 3 + 7; }")
        cases = [
            (local, "seven", lambda: 7),
            (local, "triplePlus", lambda x: (x * 3 + 7) & MAX),
            (FIELDS, "offset", lambda x: (x + 7) & MAX),
            (FIELDS, "quotient", lambda x, y: x // y if y else 0),
            (FIELDS, "remainder", lambda x, y: x % y if y else x),
            (FIELDS, "shiftWord", lambda x, y: x >> y if y < 32 else 0),
            (FIELDS, "shiftWindow", lambda x, y: x >> (y & 31)),
            ("examples/words.lor", "pairScore",
             lambda x, y: sum(min(15, sum(map(int, str(v)))) for v in (x, y))),
        ]
        for idx, (source, key, oracle) in enumerate(cases):
            word = llvm_word.lower_word(source, key)
            count += replay(root, word, 321 + idx, 77, oracle)
            opt = measure(root, key, word, 1001, "O2")
            assert opt.private_bytes == 0
            if key == "triplePlus":
                first = measure(root, key, word, 1001, "O1")
                print("triplePlus (vgprs, code bytes)", (first.vgprs, first.code_bytes),
                      (opt.vgprs, opt.code_bytes))
            if key == "shiftWord":
                first = measure(root, key, word, 1001, "O1")
                print("shiftWord (sgprs, code bytes)", (first.sgprs, first.code_bytes),
                      (opt.sgprs, opt.code_bytes))
            if key == "pairScore":
                naive = llvm_word.lower_word(source, key, baseline=True)
                alt = measure(root, "simple", naive, 1001, "O2")
                print("pairScore (vgprs, sgprs)", (alt.vgprs, alt.sgprs),
                      (opt.vgprs, opt.sgprs))
    print(f"AMDGPU compilation and {count} host work-item checks passed")


if __name__ == "__main__":
    main()
