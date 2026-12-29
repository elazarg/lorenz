"""Execute WABT's validated flat listing of a Lorenz publishing plugin.

Count the instructions in the original function. A loop's back edge targets
the first instruction in the body. The implicit function label, delimiters, instance
initialization, and host work are outside the measurements.
"""
from dataclasses import dataclass
import operator
import re
import struct
import subprocess

MASK = 2**32 - 1
BINARY = {
    "i32.add": operator.add, "i32.sub": operator.sub, "i32.mul": operator.mul,
    "i32.div_u": operator.floordiv, "i32.rem_u": operator.mod,
    "i32.and": operator.and_, "i32.or": operator.or_, "i32.xor": operator.xor,
    "i32.shl": lambda a, b: a << (b & 31), "i32.shr_u": lambda a, b: a >> (b & 31),
    "i32.eq": operator.eq, "i32.ne": operator.ne, "i32.lt_u": operator.lt,
    "i32.le_u": operator.le, "i32.gt_u": operator.gt, "i32.ge_u": operator.ge,
}
OPEN = ("block", "loop", "if")


@dataclass(frozen=True)
class Result:
    status: int
    sent: list[int] | None  # attempted payload, including a refused publication
    ops: int
    stack: int
    control: int
    loads: int
    stores: int


def _instruction(line):
    op, _, arg = line.partition(" ")
    if op in OPEN and arg in ("", "(result i32)"):
        return op, int(bool(arg))
    if op in ("i32.load", "i32.store"):
        memarg = re.fullmatch(r"(?: offset=(\d+))?(?: align=\d+)?", line[len(op):])
        if memarg:
            return op, int(memarg[1] or 0)
    if op in ("i32.const", "local.get", "local.set", "local.tee", "br", "br_if"):
        return op, int(arg)
    if line == "call 0" or line in BINARY or line in ("else", "end", "i32.eqz", "select", "return"):
        return op, 0
    raise ValueError(f"unsupported plugin instruction {line}")


class Module:
    def __init__(self, binary):
        # Default wasm2wat validation rules out ill-typed stacks and branches.
        proc = subprocess.run(["wasm2wat", "--no-debug-names", "-"], input=binary,
                              capture_output=True, timeout=15)
        if proc.returncode:
            raise ValueError(proc.stderr.decode())
        text = re.sub(r"\s*\(;.*?;\)|;;.*$", "", proc.stdout.decode(), flags=re.M)
        types, imports, exports, funcs = [], [], set(), []
        self.code, self.ends, self.alts = [], {}, {}
        labels = []
        self.pages = self.locals = 0
        for raw in text.strip().removesuffix(")").splitlines():
            line = raw.strip()
            if line == "(module":
                continue
            if line.startswith("(type "):
                types.append(line)
            elif imp := re.fullmatch(r'\(import "lorenz" "publish" \(func \(type (\d+)\)\)\)', line):
                imports.append(types[int(imp[1])])
            elif re.fullmatch(r"\(func \(type \d+\) \(param( i32){5,}\) \(result i32\)", line):
                funcs.append(line.count("i32") - 1)
            elif re.fullmatch(r"\(local( i32)+\)", line):
                self.locals += line.count("i32")
            elif mem := re.fullmatch(r"\(memory (\d+)(?: \d+)?\)", line):
                self.pages = int(mem[1])
            elif line.startswith("(export "):
                exports.add(line)
            else:
                pc = len(self.code)
                op, arg = _instruction(line if line.endswith("(result i32)") else line.removesuffix(")"))
                self.code.append((op, arg))
                if op in OPEN:
                    labels.append(pc)
                elif op == "else":
                    self.alts[labels[-1]] = pc
                elif op == "end":
                    self.ends[labels.pop()] = pc
        if (imports != ["(type (func (param i32 i32) (result i32)))"] or len(funcs) != 1 or
                exports != {'(export "memory" (memory 0))', '(export "run" (func 1))'}):
            raise ValueError("expected a Lorenz publishing plugin")
        self.arity, = funcs
        self.locals += self.arity

    def run(self, words, args, accept=True, *, limit=None):
        if len(args) != self.arity or any(not 0 <= n <= MASK for n in args):
            raise ValueError("expected unsigned plugin arguments")
        slots = list(args) + [0] * (self.locals - self.arity)
        memory = bytearray(65536 * self.pages)
        struct.pack_into(f"<{len(words)}I", memory, 0, *words)
        stack, labels = [], []
        sent = None
        pc = ops = peak = control = loads = stores = 0
        while pc < len(self.code):
            op, arg = self.code[pc]
            if op in ("else", "end"):
                start, _ = labels.pop()
                pc = self.ends[start] + 1
                continue
            ops += 1
            if limit is not None and ops > limit:
                raise RuntimeError("measurement limit exceeded")
            if op in OPEN:
                take = op != "if" or stack.pop()
                labels.append((pc, len(stack)))
                control = max(control, len(labels))
                if not take:
                    pc = self.alts[pc] + 1 if pc in self.alts else self.ends[pc]
                    continue
            elif op in ("br", "br_if"):
                if op == "br" or stack.pop():
                    if arg == len(labels):
                        break  # branch to the implicit function label
                    target = len(labels) - 1 - arg
                    start, base = labels[target]
                    kind, result = self.code[start]
                    loop = kind == "loop"
                    stack[base:] = [] if loop or not result else [stack[-1]]
                    del labels[target + int(loop):]
                    pc = start + 1 if loop else self.ends[start] + 1
                    continue
            elif op == "return":
                break
            elif op == "local.get":
                stack.append(slots[arg])
            elif op == "local.set":
                slots[arg] = stack.pop()
            elif op == "local.tee":
                slots[arg] = stack[-1]
            elif op == "i32.const":
                stack.append(arg & MASK)
            elif op == "i32.eqz":
                stack[-1] = int(stack[-1] == 0)
            elif op == "select":
                cond, no, yes = stack.pop(), stack.pop(), stack.pop()
                stack.append(yes if cond else no)
            elif op == "i32.load":
                loads += 1
                stack[-1], = struct.unpack_from("<I", memory, stack[-1] + arg)
            elif op == "i32.store":
                stores += 1
                value = stack.pop()
                struct.pack_into("<I", memory, stack.pop() + arg, value)
            elif op == "call":
                if sent is not None:
                    raise ValueError("multiple publish calls")
                length, offset = stack.pop(), stack.pop()
                sent = list(struct.unpack_from(f"<{length}I", memory, offset))
                stack.append(int(accept))
            else:
                b, a = stack.pop(), stack.pop()
                stack.append(BINARY[op](a, b) & MASK)
            peak = max(peak, len(stack))
            pc += 1
        return Result(stack[-1], sent, ops, peak, control, loads, stores)
