"""Replay trusted LLVM 21 gfx90a map objects offline from their disassembly.

Run from the repository root after lake build. With --corpus DIR, use an
existing tests/gpu_solver.py coverage directory. No hardware is required.
"""
import argparse
from collections import Counter
from contextlib import redirect_stdout
from functools import cache
import io
import operator
from pathlib import Path
import random
import re
import subprocess
import sys
from tempfile import TemporaryDirectory


WORD = (1 << 32) - 1
WAVE = 64
THREADS = 128
# Each pointer carries a different high word. Offsets cross three
# different low-word boundaries, exercising VCC carry propagation.
KERNARG = 0x4000001000
INPUT = (0x11fffff800, 0x22fffffe80)
OUTPUT = 0x33ffffff40

# Independently evaluate the source expressions in the coverage survey.
# Unbounded integers suffice until the final truncation in these examples.
REFERENCE = {
    "x": lambda x: x, "x + 7": lambda x: x + 7, "x - 7": lambda x: x - 7,
    "-x": lambda x: -x, "~x": lambda x: ~x, "x * 3 + 7": lambda x: x * 3 + 7,
    "x * 5": lambda x: x * 5, "x & 15": lambda x: x & 15,
    "x | 15": lambda x: x | 15, "x ^ 15": lambda x: x ^ 15,
    "x >> 4": lambda x: x >> 4, "x << 3": lambda x: x << 3,
    "x >> (y & 31)": lambda x, y: x >> (y % 32),
    "x >> y": lambda x, y: x >> y if y < 32 else 0,
    "x << y": lambda x, y: x << y if y < 32 else 0,
    "x + y": operator.add, "x - y": operator.sub, "x * y": operator.mul,
    "x & y": operator.and_, "x | y": operator.or_, "x ^ y": operator.xor,
    "y - x": lambda x, y: y - x, "min(x,y)": min, "max(x,y)": max,
    "x < y": operator.lt, "(x * 3 + 7) ^ (y & 31)": lambda x, y: (3*x + 7) ^ (y & 31),
    "x / 8": lambda x: x // 8, "x % 16": lambda x: x % 16,
    "(x & 3) | (x & 12)": lambda x: (x & 3) | (x & 12),
    "x + 2147483643": lambda x: x + 2147483643,
}


def assemble(instructions):
    p = subprocess.run(
        ["llvm-mc-21", "-triple=amdgcn-amd-amdhsa", "-mcpu=gfx90a", "-show-encoding"],
        input="\n".join(instructions) + "\n", text=True, capture_output=True, timeout=10)
    if p.returncode:
        raise ValueError("gfx90a assembler rejected instruction: " + p.stderr.strip())
    return [bytes(int(n, 16) for n in line.split(","))
            for line in re.findall(r"encoding: \[([^]]+)\]", p.stdout)]


def decode(image):
    """Take mnemonics, operands and byte addresses from LLVM's disassembler."""
    text = subprocess.check_output(["llvm-objdump-21", "-d", "--disassemble-symbols=run", "-"],
                                   input=image, timeout=10).decode()
    code = {}
    assembly, encodings = [], []
    for line in text.split("<run>:\n", 1)[1].splitlines():
        inst, _, location = line.partition("//")
        address, _, raw = location.partition(":")
        pc = int(address, 16)
        assembly.append(inst.strip())
        encodings.append(b"".join(int(w, 16).to_bytes(4, "little") for w in raw.split()
                                  if re.fullmatch(r"[0-9A-Fa-f]{8}", w)))
        op, _, args = inst.strip().partition(" ")
        op = op.removesuffix("_e32").removesuffix("_e64")
        code[pc] = (op, args.split(", ") if args else [])
        if op == "s_endpgm":
            # LLVM can print an illegal VGPR pair or round an SGPR
            # pair down in the operands. Require legal, identical encodings.
            if assemble(assembly) != encodings:
                raise ValueError("gfx90a reassembly changed instruction bytes")
            return code
    raise ValueError("missing s_endpgm")


@cache
def fields(key):
    if "[" not in key:
        return (key,)
    lo, hi = map(int, key[2:-1].split(":"))
    return tuple(key[0] + str(i) for i in range(lo, hi + 1))


PENDING = object()


def read(regs, key):
    result = 0
    for i, k in enumerate(fields(key)):
        val = regs.get(k)
        if val is None or val is PENDING:
            raise ValueError(f"read of uninitialized or pending {k}")
        result |= val << (32*i)
    return result


def writable(regs, key):
    # A high half may be dead as a result but still clobber a live load.
    for k in fields(key):
        if regs.get(k) is PENDING:
            raise ValueError(f"overwrite of pending {k}")


def write(regs, key, value):
    writable(regs, key)
    for i, k in enumerate(fields(key)):
        regs[k] = (value >> (32*i)) & WORD


def enqueue(queue, writes):
    # Reserve each destination until the wait guarantees completion.
    for regs, key, _ in writes:
        writable(regs, key)
        for k in fields(key):
            regs[k] = PENDING
    queue.append(writes)


def retire(writes):
    for regs, key, value in writes:
        for i, k in enumerate(fields(key)):
            if regs.get(k) is not PENDING:
                raise ValueError(f"lost pending {k}")
            regs[k] = (value >> (32*i)) & WORD


ALU = {
    "v_mov_b32": lambda x: x, "v_not_b32": operator.invert,
    "v_add_u32": operator.add, "v_sub_u32": operator.sub, "v_mul_lo_u32": operator.mul,
    "v_min_u32": min, "v_max_u32": max, "v_and_b32": operator.and_,
    "v_or_b32": operator.or_, "v_xor_b32": operator.xor,
    "v_lshlrev_b32": lambda n, x: x << (n & 31),
    "v_lshrrev_b32": lambda n, x: x >> (n & 31),
    "v_lshlrev_b64": lambda n, x: x << (n & 63),
    "v_lshl_or_b32": lambda x, n, y: (x << (n & 31)) | y,
    "v_lshl_add_u32": lambda x, n, y: (x << (n & 31)) + y,
    "v_cmp_gt_u32": operator.gt, "v_cmp_lt_u32": operator.lt,
    "v_cmp_eq_u32": operator.eq, "v_cmp_ne_u32": operator.ne,
    "v_cndmask_b32": lambda x, y, cond: y if cond else x,
}


def vector(op, args, s, v, active):
    """Use the incoming carry mask for all lanes before writing its successor."""
    dst, *sources = args
    flags = None
    if op in ("v_add_co_u32", "v_addc_co_u32", "v_mad_u64_u32"):
        flags = sources.pop(0)
    elif op.startswith("v_cmp_"):
        flags = dst
    mask = 0
    for lane in active:
        vals = []
        for k in sources:
            if k == "vcc":
                vals.append((s["vcc"] >> lane) & 1)
            elif k.startswith(("s", "v")):
                vals.append(read(s if k[0] == "s" else v[lane], k))
            else:
                vals.append(int(k, 0) & WORD)
        if op == "v_mad_u64_u32":
            value = vals[0] * vals[1] + vals[2]
            mask |= (value >> 64) << lane
        elif op in ("v_add_co_u32", "v_addc_co_u32"):
            value = sum(vals)
            mask |= (value >> 32) << lane
        else:
            value = ALU[op](*vals)
            if flags:
                mask |= value << lane
                continue
        write(v[lane], dst, value)
    if flags == "vcc":
        s["vcc"] = mask
    elif flags:
        write(s, flags, mask)


def wave(code, group, first, pointers, memory, stats, full_wait=False):
    """One wave with shared SGPRs and a separate VGPR file per lane."""
    s = {"s6": group}
    write(s, "s[4:5]", KERNARG)
    v = [{"v0": first + lane} for lane in range(WAVE)]
    active = range(WAVE)
    loads, stores = [[] for _ in active], [[] for _ in active]
    pending = {"lgkmcnt": [], "vmcnt": []}
    pcs = list(code)
    i = 0
    while i < len(pcs):
        pc = pcs[i]
        op, a = code[pc]
        i += 1
        stats[op] += 1
        if op == "s_endpgm":
            if any(pending.values()):
                raise ValueError("unresolved load")
            return loads, stores
        if op.startswith("v_"):
            vector(op, a, s, v, active)
        elif op == "s_movk_i32":
            imm = int(a[1], 0)
            write(s, a[0], imm - (1 << 16) if imm & 0x8000 else imm)
        elif op == "s_and_saveexec_b64":
            saved = sum(1 << j for j in active)
            active = [j for j in active if (read(s, a[1]) >> j) & 1]
            write(s, a[0], saved)
        elif op == "s_cbranch_execz":
            if not active:
                stats["taken"] += 1
                target = pc + 4 + 4 * int(a[0], 0)
                if target <= pc or target not in code:
                    raise ValueError("invalid branch target")
                i = pcs.index(target)
        elif op in ("s_load_dwordx4", "s_load_dwordx2"):
            address = read(s, a[1]) + int(a[2], 0) - KERNARG
            size = int(op[-1]) * 4
            if address < 0 or address % 4 or address + size > len(pointers):
                raise ValueError("invalid argument load")
            value = int.from_bytes(pointers[address:address+size], "little")
            enqueue(pending["lgkmcnt"], [(s, a[0], value)])
        elif op == "s_waitcnt":
            counter, n = a[0][:-1].split("(")
            queue = pending[counter]
            if counter == "lgkmcnt" and int(n):
                raise ValueError("partial scalar wait unsupported")
            # Explore a second schedule where all loads have already
            # arrived by the time of the first partial wait.
            while len(queue) > (0 if full_wait else int(n)):
                retire(queue.pop(0))
        elif op == "global_load_dword" and a[2] == "off":
            writes = []
            for j in active:
                addr = read(v[j], a[1])
                if addr not in memory:
                    raise ValueError("invalid global read")
                loads[j].append(addr)
                writes.append((v[j], a[0], memory[addr]))
            enqueue(pending["vmcnt"], writes)
        elif op == "global_store_dword" and a[2] == "off":
            for j in active:
                stores[j].append((read(v[j], a[0]), read(v[j], a[1])))
        elif op != "s_nop":
            raise ValueError(f"unsupported instruction {op}")
    raise ValueError("fell through without s_endpgm")


def replay(image, items, expr, stats, *, full_wait=False):
    code = decode(image)
    edges = [0, 1, 7, 15, 17, 31, 32, 33, 63, 64, 65, 511, 512, 513, 4095, 4096, 4097,
             1 << 31, WORD - 1, WORD]
    rng = random.Random(0x90A)
    pairs = [(x, y) for x in edges for y in edges]
    pairs += [(rng.getrandbits(32), rng.getrandbits(32)) for _ in range(items - len(pairs))]
    arrays = INPUT if "y" in expr else INPUT[:1]
    pointers = b"".join(base.to_bytes(8, "little") for base in (*arrays, OUTPUT))
    memory = {base + i*4: pairs[i][j] for j, base in enumerate(arrays) for i in range(items)}
    for group in range((items + THREADS - 1) // THREADS):
        for first in range(0, THREADS, WAVE):
            loads, stores = wave(code, group, first, pointers, memory, stats, full_wait)
            for j in range(WAVE):
                i = group * THREADS + first + j
                expect = []
                addresses = []
                if i < items:
                    value = REFERENCE[expr](*pairs[i][:len(arrays)]) & WORD
                    expect = [(OUTPUT + 4*i, value)]
                    addresses = [base + 4*i for base in arrays]
                if sorted(loads[j]) != addresses:
                    raise ValueError(f"wrong input addresses at index {i}")
                if stores[j] != expect:
                    raise ValueError(f"wrong output at index {i}: {stores[j]} expected {expect}")
                stats["active" if i < items else "idle"] += 1


def replace_once(image, a, b):
    if len(a) != len(b) or image.count(a) != 1:
        raise ValueError(f"expected a unique same-width mutation of {a.hex()}")
    return image.replace(a, b)


def change(image, old, new):
    """Use the assembler to edit a single instruction in the linked object."""
    return replace_once(image, *assemble([old, new]))


def controls(add, shift, triple, mixed):
    def reject(image, items, expr, reason, **options):
        try:
            replay(image, items, expr, Counter(), **options)
        except ValueError as e:
            if reason not in str(e):
                raise
            print("caught", e)
        else:
            raise AssertionError(f"missed {reason}")

    # Mutate only the result while keeping every access valid.
    wrong = change(add, "v_add_u32_e32 v2, 7, v2", "v_add_u32_e32 v2, 8, v2")
    reject(wrong, 1001, "x + 7", "wrong output")
    wrong = change(shift, "v_cmp_gt_u32_e32 vcc, 32, v2", "v_cmp_gt_u32_e32 vcc, 33, v2")
    reject(wrong, 1001, "x >> y", "wrong output")
    wrong = change(add, "s_movk_i32 s0, 1001", "s_movk_i32 s0, 1002")
    reject(wrong, 1001, "x + 7", "invalid global read")
    wrong = change(add, "s_waitcnt vmcnt(0)", "s_waitcnt vmcnt(1)")
    reject(wrong, 1001, "x + 7", "pending")

    # Only the low half of the multiply-add is used. Moving it to v4
    # writes v5 too, where a second load may still be in flight. With
    # both loads already complete, the multiply-add destroys the input.
    expr = "(x * 3 + 7) ^ (y & 31)"
    replay(mixed, 1001, expr, Counter(), full_wait=True)
    wrong = change(mixed, "v_mad_u64_u32 v[2:3], s[0:1], v4, 3, 7",
                   "v_mad_u64_u32 v[4:5], s[0:1], v4, 3, 7")
    wrong = change(wrong, "v_xor_b32_e32 v2, v2, v3", "v_xor_b32_e32 v2, v4, v3")
    reject(wrong, 1001, expr, "overwrite of pending v5")
    reject(wrong, 1001, expr, "wrong output at index 1:", full_wait=True)

    # Malformed tuples need raw bytes. Move both the multiply-add result
    # and the store source so the arithmetic alone would still pass.
    wrong = replace_once(triple, bytes.fromhex("0200e8d1"), bytes.fromhex("0300e8d1"))
    wrong = change(wrong, "global_store_dword v[0:1], v2, off", "global_store_dword v[0:1], v3, off")
    reject(wrong, 1001, "x * 3 + 7", "assembler rejected")
    # The disassembler prints the odd saved EXEC pair as s[0:1] with a warning.
    wrong = replace_once(add, bytes.fromhex("6a2080be"), bytes.fromhex("6a2081be"))
    reject(wrong, 1001, "x + 7", "reassembly changed")

    # Only the 935-item case has an entirely empty wave. The last wave
    # takes the branch, so corrupting its target now has an observable effect.
    short = change(add, "s_movk_i32 s0, 1001", "s_movk_i32 s0, 935")
    stats = Counter()
    replay(short, 935, "x + 7", stats)
    if stats["taken"] != 1 or stats["s_endpgm"] != 16:
        raise AssertionError("expected one early exit and sixteen finished waves")
    branch = next(int(a[0]) for op, a in decode(short).values() if op == "s_cbranch_execz")
    wrong = change(short, f"s_cbranch_execz {branch}", f"s_cbranch_execz {branch - 1}")
    reject(wrong, 935, "x + 7", "invalid branch target")


def study(root):
    src = (root / "survey.lorlib").read_text()
    functions = re.findall(r"^fn (f\d+)\(.*?return (.+); }$", src, re.MULTILINE)
    if sorted(expr for _, expr in functions) != sorted(REFERENCE):
        raise ValueError("expected the 30-function arithmetic survey")
    stats = Counter()
    samples = {}
    for name, expr in functions:
        for items in [1001, 1024]:
            for mode in ["O1", "O2"]:
                path = root / f"{name}-{items}-{mode}.hsaco"
                image = path.read_bytes()
                try:
                    replay(image, items, expr, stats)
                except Exception as e:
                    raise RuntimeError(f"{path.name} {expr}: {e}") from e
                if items == 1001:
                    samples[expr, mode] = image
    print(f"{4 * len(functions)} objects, {stats['s_endpgm']} waves, "
          f"{stats['active']} active lanes, {stats['idle']} idle lanes")
    controls(samples["x + 7", "O1"], samples["x >> y", "O1"], samples["x * 3 + 7", "O1"],
             samples["(x * 3 + 7) ^ (y & 31)", "O2"])
    print("All arithmetic, access, termination and mutation checks passed")


def main():
    p = argparse.ArgumentParser(description="Replay the gfx90a map survey without device hardware.")
    p.add_argument("--corpus", type=Path, help="reuse a trusted local coverage directory")
    args = p.parse_args()
    if args.corpus:
        study(args.corpus)
    else:
        # Only the generation step imports the compiler driver. Replay every
        # proposal, including those outside the native proof fragment.
        sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tests"))
        from gpu_solver import coverage
        with TemporaryDirectory() as name:
            root = Path(name)
            with redirect_stdout(io.StringIO()):
                coverage(root)
            study(root)


if __name__ == "__main__":
    main()
