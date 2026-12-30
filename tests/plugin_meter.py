"""Execute WABT's validated flat listing of a Lorenz publishing plugin.

Count the instructions in the original function. A loop's back edge targets
the first instruction in the body. The implicit function label, delimiters, instance
initialization, and host work are outside the measurements. The export and
length guard determine the number and size of the immutable input regions.
Only initialized bytes of those regions and the written scratch prefix exist.
"""
from collections.abc import Sequence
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


def _input_limit(code, readers, locals_):
    """Decode the maximum-length calculation and bound from the flat listing."""
    if readers == 1 and not any(op in ("i32.load", "i32.store", "call") for op, _ in code):
        return 0  # no instruction can access linear memory
    top = 0 if readers == 1 else locals_ - 1
    pc = 0
    if readers > 1:
        if code[:2] != [("local.get", 0), ("local.set", top)]:
            raise ValueError("expected a reader maximum")
        pc = 2
        for slot in range(5, 4 + readers):
            update = [("local.get", top), ("local.get", slot), ("i32.lt_u", 0), ("if", 1),
                      ("local.get", slot), ("else", 0), ("local.get", top), ("end", 0),
                      ("local.set", top)]
            if code[pc:pc+len(update)] != update:
                raise ValueError("invalid reader maximum")
            pc += len(update)
    guard = [("i32.gt_u", 0), ("if", 0), ("i32.const", 0), ("return", 0), ("end", 0)]
    if (code[pc:pc+1] != [("local.get", top)] or code[pc+2:pc+7] != guard or
            code[pc+1][0] != "i32.const" or code[pc+1][1] < 0):
        raise ValueError("missing reader length guard")
    return code[pc+1][1]


class _Memory:
    def __init__(self, module, words, args):
        self.sources = [words] if module.readers == 1 else words
        if len(self.sources) != module.readers:
            raise ValueError("wrong number of input arrays")
        self.lengths = [args[0], *args[5:4+module.readers]]
        self.stride = 4 * module.input_limit
        self.base = module.scratch
        self.end = 65536 * module.pages
        self.inputs = None
        self.output = bytearray()

    def stage(self):
        # Denied runs need no input data, even for a length of 2^32 - 1.
        if self.inputs is None:
            self.inputs = []
            for xs, n in zip(self.sources, self.lengths):
                if not isinstance(xs, Sequence) or 4*n > self.stride or n > len(xs):
                    raise ValueError("uninitialized reader prefix")
                self.inputs.append(struct.pack(f"<{n}I", *xs[:n]))

    def load(self, address, offset, reads):
        # An effective address does not wrap at 32 bits. A cursor cannot
        # enter the next reader, even if both prefixes are completely full.
        if address + offset + 4 > self.end:
            raise struct.error("load outside linear memory")
        self.stage()
        if not self.stride or offset >= self.base:
            raise ValueError("load outside input regions")
        reader, disp = divmod(offset, self.stride)
        data = self.inputs[reader]
        if address + disp + 4 > len(data):
            raise ValueError("load outside initialized reader prefix")
        if reads is not None:
            reads.append((reader, address + disp))
        return struct.unpack_from("<I", data, address + disp)[0]

    def store(self, address, value):
        self.stage()
        pos = address - self.base
        if address + 4 > self.end or not 0 <= pos <= len(self.output):
            raise ValueError("store outside scratch prefix")
        self.output[pos:pos+4] = struct.pack("<I", value)

    def publish(self, address, length):
        self.stage()
        if address != self.base or 4*length > len(self.output):
            raise ValueError("publication outside written scratch prefix")
        return list(struct.unpack_from(f"<{length}I", self.output))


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
            elif mem := re.fullmatch(r"\(memory (\d+) \1\)", line):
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
        if len(exports) != 2 or '(export "memory" (memory 0))' not in exports:
            raise ValueError("expected plugin function and memory exports")
        exports.remove('(export "memory" (memory 0))')
        entry = re.fullmatch(r'\(export "run([1-9][0-9]*)?" \(func 1\)\)', exports.pop())
        if (imports != ["(type (func (param i32 i32) (result i32)))"] or len(funcs) != 1 or
                not self.pages or not entry or entry[1] == "1"):
            raise ValueError("expected a Lorenz publishing plugin")
        self.arity, = funcs
        self.locals += self.arity
        self.readers = int(entry[1] or 1)
        if self.arity < self.readers + 4:
            raise ValueError("too few parameters for reader lengths and grants")
        if self.readers > 1 and self.locals == self.arity:
            raise ValueError("missing local for reader maximum")
        self.input_limit = _input_limit(self.code, self.readers, self.locals)
        self.scratch = 4 * self.readers * self.input_limit
        if self.scratch > min(MASK, 65536 * self.pages):
            raise ValueError("input regions exceed memory")

    def run(self, words, args, accept=True, *, limit=None, reads=None):
        """Use one flat vector or N vectors. Supply the raw guest arguments
        [length0, steps, cells, frames, calls, *other_lengths, *parameters].
        Pass a list as reads to record each (reader, byte offset within reader).
        """
        if len(args) != self.arity or any(not isinstance(n, int) or not 0 <= n <= MASK for n in args):
            raise ValueError("expected unsigned plugin arguments")
        slots = list(args) + [0] * (self.locals - self.arity)
        memory = _Memory(self, words, args)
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
                stack[-1] = memory.load(stack[-1], arg, reads)
            elif op == "i32.store":
                stores += 1
                value = stack.pop()
                memory.store(stack.pop() + arg, value)
            elif op == "call":
                if sent is not None:
                    raise ValueError("multiple publish calls")
                length, offset = stack.pop(), stack.pop()
                sent = memory.publish(offset, length)
                stack.append(int(accept))
            else:
                b, a = stack.pop(), stack.pop()
                stack.append(BINARY[op](a, b) & MASK)
            peak = max(peak, len(stack))
            pc += 1
        return Result(stack[-1], sent, ops, peak, control, loads, stores)
