"""Execute WABT's validated flat listing of a Lorenz publishing plugin.

Count visits in the entry and its private functions. A loop's back edge targets
the first instruction in the body. The implicit function label, delimiters, instance
initialization, and host work are outside the measurements. The export and
length guard determine the number and size of the immutable input regions.
In a chain the producer's retained prefix becomes one more immutable reader.
Only the consumer can publish.
"""
from collections.abc import Sequence
from dataclasses import dataclass
from functools import cached_property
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
    if line in ("call 0", "call 2", "call 3"):
        return op, int(arg)
    if line in BINARY or line in ("else", "end", "i32.eqz", "select", "return"):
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
        self.cut = module.cut
        self.middle = module.readers * self.stride
        self.scratch = module.scratch
        self.base = self.middle
        self.intermediate = None
        self.end = 65536 * module.pages
        self.store_end = self.scratch if module.chain else self.end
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

    def seal(self, length):
        # A rollback can leave words past the producer's returned length.
        # Never make those words readable by the consumer.
        if 4*length > len(self.output):
            raise ValueError("intermediate length exceeds written prefix")
        self.intermediate = self.output[:4*length]
        self.output = bytearray()
        self.base, self.store_end = self.scratch, self.end

    def load(self, address, offset, reads):
        # An effective address does not wrap at 32 bits. A cursor cannot
        # enter the next reader, even if both prefixes are completely full.
        if address + offset + 4 > self.end:
            raise struct.error("load outside linear memory")
        self.stage()
        if offset < self.middle:
            reader, disp = divmod(offset, self.stride)
            if (reader < self.cut) != (self.intermediate is None):
                raise ValueError("reader belongs to the other pass")
            data = self.inputs[reader]
        elif self.intermediate is not None and offset < self.scratch:
            reader, disp = len(self.inputs), offset - self.middle
            data = self.intermediate
        else:
            raise ValueError("load outside input regions")
        if address + disp + 4 > len(data):
            raise ValueError("load outside initialized reader prefix")
        if reads is not None:
            reads.append((reader, address + disp))
        return struct.unpack_from("<I", data, address + disp)[0]

    def load_pending(self, address, mark, index, count, reads):
        # Rollback can leave stale bytes after count. Require the entire
        # claimed prefix to have been written during this pass.
        if address != 4*index or not mark <= index < count or 4*count > len(self.output):
            raise ValueError("load outside pending scratch prefix")
        if reads is not None:
            reads.append((-1, self.base + address))
        return struct.unpack_from("<I", self.output, address)[0]

    def store(self, address, value):
        self.stage()
        pos = address - self.base
        if address + 4 > self.store_end or not 0 <= pos <= len(self.output):
            raise ValueError("store outside scratch prefix")
        self.output[pos:pos+4] = struct.pack("<I", value)

    def publish(self, address, length):
        self.stage()
        if address != self.scratch or 4*length > len(self.output):
            raise ValueError("publication outside written scratch prefix")
        return list(struct.unpack_from(f"<{length}I", self.output))


class _Function:
    def __init__(self, arity, results):
        self.arity = self.locals = arity
        self.results = results
        self.code, self.ends, self.alts = [], {}, {}
        self.labels = []

    def append(self, line):
        pc = len(self.code)
        op, arg = _instruction(line if line.endswith("(result i32)") else line.removesuffix(")"))
        self.code.append((op, arg))
        if op in OPEN:
            self.labels.append(pc)
        elif op == "else":
            self.alts[self.labels[-1]] = pc
        elif op == "end":
            self.ends[self.labels.pop()] = pc

    @cached_property
    def count(self):
        # The producer returns its count last. Other passes supply it as
        # the second argument to publish. The mark is the following local.
        pc = len(self.code) if self.results == 2 else self.code.index(("call", 0))
        op, slot = self.code[pc-1]
        if op != "local.get" or slot < self.arity:
            raise ValueError("missing scratch counter")
        return slot

    def update_site(self, pc):
        """Identify the guarded cursor and corresponding write-back site."""
        if pc < 11 or pc-4 not in self.alts:
            raise ValueError("unguarded scratch load")
        cur = self.code[pc-3][1]
        guard = [("local.tee", cur), ("local.get", self.count+1), ("i32.ge_u", 0),
                 ("local.get", cur), ("local.get", self.count), ("i32.lt_u", 0),
                 ("i32.and", 0), ("if", 0), ("local.get", cur),
                 ("i32.const", 2), ("i32.shl", 0)]
        store = self.alts[pc-4] - 3  # store, const 1, set hit, else
        if (cur <= self.count+1 or self.code[pc-11:pc] != guard or
                store <= pc or self.code[store] != ("i32.store", self.code[pc][1])):
            raise ValueError("malformed pending update")
        return cur, store


def _chain_cut(gate, first, last, readers):
    """Recover the reader partition from the wrapper's two argument lists."""
    calls = [[i for op, i in f.code if op == "call"] for f in (gate, first, last)]
    if (calls != [[2, 3], [], [0]] or first.arity + last.arity != gate.arity + 5 or
            any(op in ("i32.load", "i32.store") for op, _ in gate.code)):
        raise ValueError("invalid chain call structure")
    pc = gate.code.index(("call", 2))
    words = 4 + readers
    # Lengths and grants precede all word parameters. Count those passed
    # to the producer, including its first length in local zero.
    cut = sum(slot < words for _, slot in gate.code[pc-first.arity:pc]) - 4
    if not 1 <= cut <= readers:
        raise ValueError("invalid chain reader partition")
    split = words + first.arity - (4 + cut)
    front = [*range(4 + cut), *range(words, split)]
    back = [gate.arity, 1, 2, 3, 4, *range(4 + cut, words), *range(split, gate.arity)]
    expected = ([("local.get", i) for i in front] +
                [("call", 2), ("local.set", gate.arity), ("i32.eqz", 0), ("if", 0),
                 ("i32.const", 1), ("return", 0), ("end", 0)] +
                [("local.get", i) for i in back] + [("call", 3)])
    if gate.code[pc-first.arity:] != expected:
        raise ValueError("invalid chain forwarding")
    return cut


class Module:
    def __init__(self, binary):
        # Default wasm2wat validation rules out ill-typed stacks and branches.
        proc = subprocess.run(["wasm2wat", "--no-debug-names", "-"], input=binary,
                              capture_output=True, timeout=15)
        if proc.returncode:
            raise ValueError(proc.stderr.decode())
        text = re.sub(r"\s*\(;.*?;\)|;;.*$", "", proc.stdout.decode(), flags=re.M)
        types, imports, exports, funcs = [], [], set(), []
        scratch = None
        self.pages = 0
        for raw in text.strip().removesuffix(")").splitlines():
            line = raw.strip()
            if line == "(module":
                continue
            if line.startswith("(type "):
                types.append(line)
            elif imp := re.fullmatch(r'\(import "lorenz" "publish" \(func \(type (\d+)\)\)\)', line):
                imports.append(types[int(imp[1])])
            elif fn := re.fullmatch(r"\(func \(type \d+\) \(param((?: i32){5,})\) \(result( i32(?: i32)?)\)", line):
                funcs.append(_Function(fn[1].count("i32"), fn[2].count("i32")))
            elif re.fullmatch(r"\(local( i32)+\)", line):
                funcs[-1].locals += line.count("i32")
            elif loc := re.fullmatch(r"\(global i32 \(i32.const (-?\d+)\)\)", line):
                if scratch is not None:
                    raise ValueError("multiple scratch globals")
                scratch = int(loc[1]) & MASK
            elif mem := re.fullmatch(r"\(memory (\d+) \1\)", line):
                self.pages = int(mem[1])
            elif line.startswith("(export "):
                exports.add(line)
            elif funcs:
                funcs[-1].append(line)
            else:
                raise ValueError(f"unexpected plugin declaration {line}")
        self.chain = scratch is not None
        if self.chain:
            if '(export "scratch" (global 0))' not in exports:
                raise ValueError("missing chain scratch export")
            exports.remove('(export "scratch" (global 0))')
        if len(exports) != 2 or '(export "memory" (memory 0))' not in exports:
            raise ValueError("expected plugin function and memory exports")
        exports.remove('(export "memory" (memory 0))')
        entry = re.fullmatch(r'\(export "run([1-9][0-9]*)?" \(func 1\)\)', exports.pop())
        results = [1, 2, 1] if self.chain else [1]
        if (imports != ["(type (func (param i32 i32) (result i32)))"] or
                [f.results for f in funcs] != results or not self.pages or not entry or entry[1] == "1"):
            raise ValueError("expected a Lorenz publishing plugin")
        self.functions = funcs
        gate = funcs[0]
        self.code = gate.code
        self.arity = gate.arity
        # The wrapper stays live while its two helpers run sequentially.
        self.locals = gate.locals + max((f.locals for f in funcs[1:]), default=0)
        self.readers = int(entry[1] or 1)
        if self.arity < self.readers + 4:
            raise ValueError("too few parameters for reader lengths and grants")
        if self.readers > 1 and gate.locals == self.arity:
            raise ValueError("missing local for reader maximum")
        self.input_limit = _input_limit(self.code, self.readers, gate.locals)
        self.scratch = 4 * self.readers * self.input_limit
        self.cut = self.readers
        if self.chain:
            self.cut = _chain_cut(*funcs, self.readers)
            if scratch % 4 or scratch < self.scratch + 4 * self.input_limit:
                raise ValueError("invalid chain scratch offset")
            self.scratch = scratch
        elif any(op == "call" and arg for op, arg in gate.code):
            raise ValueError("unexpected helper call")
        if self.scratch > min(MASK, 65536 * self.pages):
            raise ValueError("input regions exceed memory")

    def run(self, words, args, accept=True, *, limit=None, reads=None, writes=None, pending=False):
        """Use one flat vector or N vectors. Supply the raw guest arguments
        [length0, steps, cells, frames, calls, *other_lengths, *parameters].
        Pass a list as reads to record each (reader, byte offset within reader).
        For a chain reader number self.readers denotes the intermediate.
        Set pending=True for emitted updates. A guarded scratch read records
        (-1, absolute byte address). Pass a list as writes for the absolute
        byte address of every store, including appends and replacements.
        """
        if len(args) != self.arity or any(not isinstance(n, int) or not 0 <= n <= MASK for n in args):
            raise ValueError("expected unsigned plugin arguments")
        memory = _Memory(self, words, args)
        sent = None
        ops = peak = control = loads = stores = 0

        def execute(fn, params):
            nonlocal sent, ops, peak, control, loads, stores
            slots = list(params) + [0] * (fn.locals - fn.arity)
            stack, labels = [], []
            writeback = None
            pc = 0
            while pc < len(fn.code):
                op, arg = fn.code[pc]
                if op in ("else", "end"):
                    start, _ = labels.pop()
                    pc = fn.ends[start] + 1
                    continue
                ops += 1
                if limit is not None and ops > limit:
                    raise RuntimeError("measurement limit exceeded")
                if op in OPEN:
                    take = op != "if" or stack.pop()
                    labels.append((pc, len(stack)))
                    control = max(control, len(labels))
                    if not take:
                        pc = fn.alts[pc] + 1 if pc in fn.alts else fn.ends[pc]
                        continue
                elif op in ("br", "br_if"):
                    if op == "br" or stack.pop():
                        if arg == len(labels):
                            break  # branch to the implicit function label
                        target = len(labels) - 1 - arg
                        start, base = labels[target]
                        kind, result = fn.code[start]
                        loop = kind == "loop"
                        stack[base:] = [] if loop or not result else [stack[-1]]
                        del labels[target + int(loop):]
                        pc = start + 1 if loop else fn.ends[start] + 1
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
                    if writeback is not None:
                        raise ValueError("nested load during pending update")
                    if pending and arg == memory.base:
                        cur, store = fn.update_site(pc)
                        count, mark = slots[fn.count], slots[fn.count+1]
                        writeback = store, stack[-1], count, mark
                        stack[-1] = memory.load_pending(stack[-1], mark, slots[cur], count, reads)
                    else:
                        stack[-1] = memory.load(stack[-1], arg, reads)
                elif op == "i32.store":
                    stores += 1
                    value, address = stack.pop(), stack.pop()
                    if writeback is not None:
                        if (pc, address, slots[fn.count], slots[fn.count+1]) != writeback:
                            raise ValueError("pending update changed address or bounds")
                        writeback = None
                    elif pending and (arg != memory.base or address != 4*slots[fn.count]):
                        raise ValueError("expected append at scratch counter")
                    memory.store(address + arg, value)
                    if writes is not None:
                        writes.append(address + arg)
                elif op == "call" and arg:
                    helper = self.functions[arg-1]
                    if labels or len(stack) != helper.arity:
                        raise ValueError("unexpected stack at helper call")
                    stack = execute(helper, stack)
                    if arg == 2:
                        memory.seal(stack[-1])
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
            if writeback is not None:
                raise ValueError("missing pending update store")
            return stack[-fn.results:]

        status, = execute(self.functions[0], args)
        return Result(status, sent, ops, peak, control, loads, stores)
