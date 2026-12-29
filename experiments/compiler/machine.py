"""Meter a Lorenz module after WABT has decoded and validated it.

This is an experiment on already certified binaries. The input is WABT's
flat disassembly. The dynamic counter follows instruction addresses, never
Lorenz expressions, cost formulas or compiler annotations. The separate linear
scan also computes the ceiling when either arm of every if is possible.
"""

from dataclasses import dataclass
import operator
from pathlib import Path
import re
import subprocess

MASK = 2**32 - 1
BINARY = {
    "i32.add": operator.add, "i32.sub": operator.sub, "i32.mul": operator.mul,
    "i32.div_u": operator.floordiv, "i32.rem_u": operator.mod,
    "i32.and": operator.and_, "i32.or": operator.or_, "i32.xor": operator.xor,
    "i32.shl": lambda x, y: x << (y & 31), "i32.shr_u": lambda x, y: x >> (y & 31),
    "i32.eq": operator.eq, "i32.ne": operator.ne, "i32.lt_u": operator.lt,
    "i32.le_u": operator.le, "i32.ge_u": operator.ge, "i32.gt_u": operator.gt,
}


@dataclass(frozen=True)
class Count:
    ops: int
    stack: int
    control: int


def disassemble(path: Path):
    wat = subprocess.check_output(["wasm2wat", path], text=True, timeout=30)
    code = []
    arity = None
    slots = pages = 0
    for line in wat.splitlines():
        line = line.partition(";;")[0].strip()
        if line.startswith("(func "):
            assert arity is None and "(result i32)" in line
            arity = line.count("i32") - 1
            slots = arity
        elif line.startswith("(local "):
            slots += line.count("i32")
        elif line.startswith("(memory "):
            mem = re.fullmatch(r"\(memory \(;0;\) (\d+) (\d+)\)", line)
            assert mem and mem[1] == mem[2], line
            pages = int(mem[1])
        elif line and not line.startswith("("):
            op, _, arg = line.partition(" ")
            if op == "if":
                assert arg == "(result i32)", line
            elif op == "return)":
                op = "return"
            code.append((op, int(arg) if op in ("i32.const", "local.get", "local.set") else 0))
    assert arity is not None and code[-1][0] == "return"
    return arity, {"bytes": path.stat().st_size, "pages": pages, "locals": slots}, code


def scan(code):
    """Pair control delimiters. Count the longer arm at each join."""
    jumps = {}
    frames = []
    ops = height = stack = control = 0
    for pc, (op, _) in enumerate(code):
        if op not in ("else", "end"):
            ops += 1
        if op == "if":
            height -= 1
            frames.append((pc, ops, height))
            control = max(control, len(frames))
        elif op in ("else", "end"):
            start, other, base = frames.pop()
            assert height == base + 1
            if op == "else":
                jumps[start] = pc + 1
                frames.append((pc, ops, base))
                ops, height = other, base
            else:
                jumps[start] = pc
                ops = max(ops, other)
        elif op in ("i32.const", "local.get"):
            height += 1
        elif op == "select":
            height -= 2
        elif op in BINARY or op in ("local.set", "return"):
            height -= 1
        elif op != "i32.eqz":
            raise ValueError(f"unsupported instruction {op}")
        stack = max(stack, height)
        assert height >= 0
    assert not frames and height == 0
    return jumps, Count(ops, stack, control)


class Machine:
    def __init__(self, path: Path):
        self.arity, self.fixed, self.code = disassemble(path)
        self.jumps, self.structural = scan(self.code)

    def run(self, args):
        assert len(args) == self.arity and all(0 <= x <= MASK for x in args)
        slots = list(args) + [0] * (self.fixed["locals"] - self.arity)
        pc = ops = peak = depth = labels = 0
        stack = []
        while True:
            op, arg = self.code[pc]
            if op == "else":
                pc = self.jumps[pc]
                continue
            if op == "end":
                depth -= 1
                pc += 1
                continue
            ops += 1
            if op == "if":
                depth += 1
                labels = max(labels, depth)
                pc = pc + 1 if stack.pop() else self.jumps[pc]
                continue
            if op == "return":
                assert depth == 0 and len(stack) == 1
                return stack.pop(), Count(ops, peak, labels)
            if op == "local.set":
                slots[arg] = stack.pop()
            elif op == "local.get":
                stack.append(slots[arg])
            elif op == "i32.const":
                stack.append(arg & MASK)
            elif op == "i32.eqz":
                stack.append(int(stack.pop() == 0))
            elif op == "select":
                test, no, yes = stack.pop(), stack.pop(), stack.pop()
                stack.append(yes if test else no)
            else:
                b, a = stack.pop(), stack.pop()
                stack.append(BINARY[op](a, b) & MASK)
            peak = max(peak, len(stack))
            pc += 1
