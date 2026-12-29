"""Generate one gfx90a code object from checked Lorenz word code.

Use this as an offline backend. It neither opens a device nor submits a
kernel. Resource declarations describe the linked object returned to the
caller. They do not by themselves prove a relation to the input program.
"""
from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
import re
import subprocess
import tempfile

if __package__:
    from . import llvm_word
else:
    import llvm_word

MODES = ("O0", "O1", "O2", "O3")
TARGET = "amdgcn-amd-amdhsa"
CPU = "gfx90a"
MAX_U32 = (1 << 32) - 1


@dataclass(frozen=True)
class Report:
    threads: int
    arity: int
    wave: int
    vgprs: int
    sgprs: int
    agprs: int
    group_bytes: int
    private_bytes: int
    code_bytes: int
    vgpr_spills: int
    sgpr_spills: int
    kernarg_bytes: int


def groups(items: int, threads: int) -> int:
    if type(items) is not int or not 1 <= items <= MAX_U32:
        raise ValueError("expected 1 to 4294967295 items")
    if type(threads) is not int or not 1 <= threads <= 1024:
        raise ValueError("expected 1 to 1024 threads per workgroup")
    n = (items + threads - 1) // threads
    if n * threads > MAX_U32:
        raise ValueError("rounded launch exceeds the 32-bit HSA grid_size_x")
    return n


def kernel_ir(word: llvm_word.WordIR, items: int, threads: int) -> str:
    """Map the checked pure word function over aligned, disjoint arrays."""
    grid = groups(items, threads) * threads
    # Use an internal symbol so that only the kernel remains after inlining.
    body = word.ir.replace("define i32 @word(", "define internal i32 @word(", 1)
    if body == word.ir:
        raise ValueError("expected an LLVM word definition")
    params = [f"ptr addrspace(1) noalias nocapture readonly %in{i}" for i in range(word.arity)]
    params.append("ptr addrspace(1) noalias nocapture writeonly %out")
    lines = [
        'source_filename = "word"',
        f'target triple = "{TARGET}"',
        body,
        "declare i32 @llvm.amdgcn.workitem.id.x()",
        "declare i32 @llvm.amdgcn.workgroup.id.x()",
        f"define amdgpu_kernel void @run({', '.join(params)}) #0 !reqd_work_group_size !0 {{",
        "entry:",
        "  %lane = call i32 @llvm.amdgcn.workitem.id.x()",
        "  %group = call i32 @llvm.amdgcn.workgroup.id.x()",
        # i <= grid - 1 fits in u32 for every permitted launch. Extend to
        # 64 bits before computing byte offsets, including those above 4 GiB.
        f"  %base = mul i32 %group, {threads}",
        "  %i = add i32 %base, %lane",
    ]
    if grid != items:
        lines.extend([
            f"  %active = icmp ult i32 %i, {items}",
            "  br i1 %active, label %apply, label %done",
            "apply:",
        ])
    lines.append("  %idx = zext i32 %i to i64")
    for i in range(word.arity):
        lines.extend([
            f"  %p{i} = getelementptr i32, ptr addrspace(1) %in{i}, i64 %idx",
            f"  %x{i} = load i32, ptr addrspace(1) %p{i}, align 4",
        ])
    args = ", ".join(f"i32 %x{i}" for i in range(word.arity))
    lines.extend([
        f"  %result = call i32 @word({args})",
        "  %dst = getelementptr i32, ptr addrspace(1) %out, i64 %idx",
        "  store i32 %result, ptr addrspace(1) %dst, align 4",
    ])
    if grid != items:
        lines.extend(["  br label %done", "done:"])
    lines.extend([
        "  ret void",
        "}",
        f'attributes #0 = {{ nounwind "amdgpu-flat-work-group-size"="{threads},{threads}" }}',
        f"!0 = !{{i32 {threads}, i32 1, i32 1}}",
    ])
    return "\n".join(lines) + "\n"


def _run(*args: str, data: bytes | None = None) -> bytes:
    try:
        p = subprocess.run(args, input=data, capture_output=True, timeout=30)
    except (OSError, subprocess.TimeoutExpired) as exc:
        raise ValueError(f"cannot run {args[0]}: {exc}") from exc
    if p.returncode:
        error = p.stderr.decode("utf8", "replace").strip()
        raise ValueError(f"{args[0]} failed: {error[:500]}")
    return p.stdout


def _compile(ir: str, mode: str, dst: Path) -> None:
    if mode not in MODES:
        raise ValueError(f"unknown optimization level: {mode}")
    optimized = _run("opt-21", f"-mcpu={CPU}", f"-passes=always-inline,default<{mode}>,globaldce",
                     "-o", "-", "-", data=ir.encode("utf8"))
    obj = dst.with_suffix(".o")
    _run("llc-21", f"-{mode}", "-filetype=obj", f"-mcpu={CPU}", "-o", str(obj), "-",
         data=optimized)
    _run("ld.lld-21", "-shared", "--no-undefined", "-o", str(dst), str(obj))


def _parse_report(text: str) -> Report:
    """Read LLVM 21's display of the code object we just built."""

    def one(pattern: str, field: str) -> str:
        result = re.findall(pattern, text, re.MULTILINE)
        if len(result) != 1:
            raise ValueError(f"expected one {field} in AMDGPU metadata")
        return result[0]

    def number(key: str) -> int:
        return int(one(rf"^(?:  - |    )\.{key}: +([0-9]+)$", key))

    one(rf"^amdhsa\.target: +{TARGET}--{CPU}$", CPU)
    one(r"^amdhsa\.kernels:$", "kernel list")
    one(r"^    \.name: +run$", "kernel named run")
    one(r"^    \.symbol: +run\.kd$", "run.kd")
    one(r"^    \.uses_dynamic_stack: +false$", "fixed stack")
    threads = int(one(r"^    \.reqd_workgroup_size:\n      - ([0-9]+)\n      - 1\n      - 1$",
                      "required one-dimensional workgroup"))
    if number("max_flat_workgroup_size") != threads or not 1 <= threads <= 1024:
        raise ValueError("unexpected workgroup size")
    names = re.findall(r"^        \.name: +(\S+)$", text, re.MULTILINE)
    arity = len(names) - 1
    if names != [f"in{i}" for i in range(arity)] + ["out"]:
        raise ValueError("unexpected kernel argument names")
    if len(re.findall(r"^        \.value_kind: +global_buffer$", text, re.MULTILINE)) != len(names):
        raise ValueError("unexpected kernel pointer count")
    # The .text section includes alignment and padding after the kernel.
    # Use the dynamic symbol size for the actual machine code length.
    size = int(one(r"^ +\d+: [0-9a-fA-F]+ +([0-9]+) FUNC +GLOBAL +PROTECTED +\d+ run$",
                   "run function"))
    one(r"^ +\d+: [0-9a-fA-F]+ +64 OBJECT +GLOBAL +DEFAULT +\d+ run\.kd$", "kernel descriptor")
    return Report(threads=threads, arity=arity, wave=number("wavefront_size"),
                  vgprs=number("vgpr_count"), sgprs=number("sgpr_count"), agprs=number("agpr_count"),
                  group_bytes=number("group_segment_fixed_size"),
                  private_bytes=number("private_segment_fixed_size"), code_bytes=size,
                  vgpr_spills=number("vgpr_spill_count"), sgpr_spills=number("sgpr_spill_count"),
                  kernarg_bytes=number("kernarg_segment_size"))


def report(path: Path | str) -> Report:
    """Cross-check a locally generated object. Only inspect trusted compiler output."""
    dump = _run("llvm-readelf-21", "--dyn-syms", "--notes", "-", data=Path(path).read_bytes())
    return _parse_report(dump.decode("utf8"))


def build(wasm: bytes, items: int, threads: int, output: Path | str, *, mode: str = "O2") -> Report:
    """Build from a previously certified word module. Never overwrite a file."""
    groups(items, threads)
    word = llvm_word.lower_wasm(wasm)
    ir = kernel_ir(word, items, threads)
    with tempfile.TemporaryDirectory() as temp:
        dst = Path(temp) / "run.hsaco"
        _compile(ir, mode, dst)
        facts = report(dst)
        if facts.arity != word.arity or facts.threads != threads or facts.wave != 64:
            raise ValueError("unexpected gfx90a kernel ABI")
        data = dst.read_bytes()
    with Path(output).open("xb") as f:
        f.write(data)
    return facts
