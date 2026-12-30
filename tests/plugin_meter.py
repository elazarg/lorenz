"""Execute WABT's validated flat listing of a Lorenz publishing plugin.

Count visits in the entry and its private functions. A loop's back edge targets
the first instruction in the body. The implicit function label, delimiters, instance
initialization, and host work are outside the measurements. The export and
length guard determine the number and size of the immutable input regions.
The runBytes ABI uses byte readers and scratch. The runByteIn ABI uses
byte readers and aligned word scratch. Scalar arguments, locals, length
counters and arithmetic remain unsigned i32.
Each private call can read its own external prefixes and the retained output
of its predecessor. Scratch alternates between two regions and is initially
unwritten on every visit. Only the last helper can publish. After refusal
the same initialized payload can be offered to the next port.
An optional lookup scans the first retained prefix before the second
helper. Its calls and all publication attempts share the original grant.
"""
from bisect import bisect_right
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from functools import cached_property
from itertools import accumulate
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
WORDS = ("i32.load", "i32.store")
BYTES = ("i32.load8_u", "i32.store8")
MEMORY = WORDS + BYTES


@dataclass(frozen=True)
class Result:
    status: int | None  # None if a host attempt aborted
    sent: list[int] | None  # attempted payload, including a refused publication
    ops: int
    stack: int
    control: int
    loads: int
    stores: int


class _Abort(Exception):
    """Stop at the host call, before any result or further instruction."""


def _instruction(line):
    op, _, arg = line.partition(" ")
    if op in OPEN and arg in ("", "(result i32)"):
        return op, int(bool(arg))
    if op in MEMORY:
        memarg = re.fullmatch(r"(?: offset=(\d+))?(?: align=\d+)?", line[len(op):])
        if memarg:
            return op, int(memarg[1] or 0)
    if op in ("i32.const", "local.get", "local.set", "local.tee", "br", "br_if"):
        return op, int(arg)
    if op == "call" and arg.isdecimal():
        return op, int(arg)
    if line in BINARY or line in ("else", "end", "i32.eqz", "select", "return"):
        return op, 0
    raise ValueError(f"unsupported plugin instruction {line}")


def _input_caps(code, readers, locals_):
    """Recover each capacity in elements and the first instruction after the guard."""
    if readers == 1 and not any(op == "call" or op in MEMORY for op, _ in code):
        return [0], False, 0  # no instruction can access linear memory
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

    def bound(slot):
        nonlocal pc
        if (pc+3 > len(code) or code[pc] != ("local.get", slot) or
                code[pc+1][0] != "i32.const" or code[pc+1][1] < 0 or
                code[pc+2] != ("i32.gt_u", 0)):
            raise ValueError("missing reader length guard")
        pc += 3
        return code[pc-2][1]

    limit = bound(top)
    caps = [limit] * readers
    shaped = pc < len(code) and code[pc][0] == "local.get"
    if shaped:
        for i in range(readers):
            caps[i] = bound(0 if i == 0 else 4+i)
            if code[pc:pc+1] != [("i32.or", 0)]:
                raise ValueError("invalid reader capacity guard")
            pc += 1
        if max(caps) != limit:
            raise ValueError("inconsistent reader maximum")
    if code[pc:pc+4] != [("if", 0), ("i32.const", 0), ("return", 0), ("end", 0)]:
        raise ValueError("missing reader length guard")
    return caps, shaped, pc + 4


class _Memory:
    def __init__(self, module, words, args):
        self.input_size = module.input_size
        self.input_fmt = "B" if self.input_size == 1 else "I"
        self.output_size = module.output_size
        self.output_fmt = "B" if self.output_size == 1 else "I"
        self.sources = [words] if module.readers == 1 else words
        if len(self.sources) != module.readers:
            raise ValueError("wrong number of input arrays")
        self.lengths = [args[0], *args[5:4+module.readers]]
        self.caps, self.offsets = module.caps, module.offsets
        self.cuts = module.cuts
        self.index = 0
        self.middle = module.buffers[0][0]
        self.scratch = module.scratch
        self.buffers = module.buffers
        self.base, self.store_end = self.buffers[0]
        self.intermediate = None
        self.end = 65536 * module.pages
        self.inputs = None
        self.output = bytearray()

    def stage(self):
        # Denied runs need no input data, even for a length of 2^32 - 1.
        if self.inputs is None:
            self.inputs = []
            for xs, n, cap in zip(self.sources, self.lengths, self.caps):
                if not isinstance(xs, Sequence) or n > cap or n > len(xs):
                    raise ValueError("uninitialized reader prefix")
                try:
                    self.inputs.append(struct.pack(f"<{n}{self.input_fmt}", *xs[:n]))
                except struct.error as error:
                    if self.input_size == 1:
                        raise ValueError("expected a byte in packed input") from error
                    raise

    def seal(self, length):
        # A rollback can leave words past the producer's returned length.
        # Never make those words readable by the consumer.
        if self.output_size*length > len(self.output):
            raise ValueError("intermediate length exceeds written prefix")
        self.origin, self.origin_end = self.base, self.store_end
        self.intermediate = self.output[:self.output_size*length]
        self.index += 1
        # Even on reuse, a pass starts with no initialized output.
        self.base, self.store_end = self.buffers[self.index % 2]
        self.output = bytearray()

    def field(self, spec, row, field, offset, address):
        # Validate the actual relative address before a load or store.
        # The first producer may have written past its retained length.
        if (self.index != 1 or offset != self.origin or not 0 <= row < spec["limit"] or
                address != 4*(row*spec["stride"] + spec[field]) or
                address + 4 > len(self.intermediate)):
            raise ValueError("lookup outside retained record")

    def load(self, address, offset, reads):
        # An effective address does not wrap at 32 bits. A cursor cannot
        # enter the next reader, even if both prefixes are completely full.
        if address + offset + self.input_size > self.end:
            raise struct.error("load outside linear memory")
        self.stage()
        if offset < self.middle:
            # A run of empty readers shares the next nonempty base.
            reader = bisect_right(self.offsets, offset) - 1
            disp = offset - self.offsets[reader]
            first = self.cuts[self.index-1] if self.index else 0
            if not first <= reader < self.cuts[self.index]:
                raise ValueError("reader belongs to the other pass")
            data = self.inputs[reader]
        elif self.intermediate is not None and self.origin <= offset < self.origin_end:
            reader, disp = len(self.inputs) + self.index - 1, offset - self.origin
            data = self.intermediate
        else:
            raise ValueError("load outside input regions")
        if address + disp + self.input_size > len(data):
            raise ValueError("load outside initialized reader prefix")
        if reads is not None:
            reads.append((reader, address + disp))
        return struct.unpack_from("<" + self.input_fmt, data, address + disp)[0]

    def load_pending(self, address, mark, index, count, reads):
        # Rollback can leave stale bytes after count. Require the entire
        # claimed prefix to have been written during this pass.
        if (address != self.output_size*index or not mark <= index < count or
                self.output_size*count > len(self.output)):
            raise ValueError("load outside pending scratch prefix")
        if reads is not None:
            reads.append((-1, self.base + address))
        return struct.unpack_from("<" + self.output_fmt, self.output, address)[0]

    def store(self, address, value):
        self.stage()
        pos = address - self.base
        if (address + self.output_size > self.store_end or not 0 <= pos <= len(self.output) or
                (self.input_size != self.output_size and pos % self.output_size)):
            raise ValueError("store outside scratch prefix")
        # Only store8 discards high bits. Loads zero extend the stored byte.
        if self.output_size == 1:
            value &= 255
        self.output[pos:pos+self.output_size] = struct.pack("<" + self.output_fmt, value)

    def publish(self, address, length):
        self.stage()
        if (address != self.scratch or address != self.base or
                self.output_size*length > len(self.output)):
            raise ValueError("publication outside written scratch prefix")
        return list(struct.unpack_from(f"<{length}{self.output_fmt}", self.output))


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
        # Producers return the count last. The terminal helper supplies it
        # as the second argument to publish. The mark is the following local.
        pc = len(self.code) if self.results == 2 else self.code.index(("call", 0))
        op, slot = self.code[pc-1]
        if op != "local.get" or slot < self.arity:
            raise ValueError("missing scratch counter")
        return slot

    def update_site(self, pc):
        """Identify the guarded cursor and any corresponding write-back site."""
        if pc < 11 or pc-4 not in self.alts:
            raise ValueError("unguarded scratch load")
        cur = self.code[pc-3][1]
        if self.code[pc][0] == "i32.load8_u":
            scale, operation, store_op = 1073741823, "i32.and", "i32.store8"
        else:
            scale, operation, store_op = 2, "i32.shl", "i32.store"
        guard = [("local.tee", cur), ("local.get", self.count+1), ("i32.ge_u", 0),
                 ("local.get", cur), ("local.get", self.count), ("i32.lt_u", 0),
                 ("i32.and", 0), ("if", 0), ("local.get", cur),
                 ("i32.const", scale), (operation, 0)]
        if cur <= self.count+1 or self.code[pc-11:pc] != guard:
            raise ValueError("malformed pending update")
        store = self.alts[pc-4] - 3  # store, const 1, set hit, else
        if store == pc+1:
            # Only a load and binding before the success flag. Keep checking
            # both arms so an incomplete update cannot masquerade as a read.
            old, flag = self.code[pc+1], self.code[pc+3]
            if (old[0] != "local.set" or flag[0] != "local.set" or
                    old[1] >= self.count or flag[1] >= self.count or
                    self.code[pc+2:pc+8] != [("i32.const", 1), flag, ("else", 0),
                                             ("i32.const", 0), flag, ("end", 0)]):
                raise ValueError("malformed pending read")
            return cur, None
        if store <= pc or self.code[store] != (store_op, self.code[pc][1]):
            raise ValueError("malformed pending update")
        return cur, store


def _price(gate, start, stop, slots):
    """Check scope and expression depth on both arms of a price."""
    nodes = 0

    def depth(pc, end, nesting):
        nonlocal nodes
        stack = []
        while pc < end:
            op, arg = gate.code[pc]
            nodes += 1
            if nodes > 32768 or nesting >= 512:
                raise ValueError("admission price exceeds expression limits")
            if op == "i32.const" or (op == "local.get" and arg < slots):
                stack.append(1)
            elif op in ("i32.add", "i32.mul", "i32.lt_u", "i32.div_u") and len(stack) >= 2:
                if op == "i32.div_u":
                    prev, divisor = gate.code[pc-1]
                    if prev != "i32.const" or not divisor or not -(2**31) <= divisor < 2**31:
                        raise ValueError("invalid admission price divisor")
                stack.append(1 + max(stack.pop(), stack.pop()))
            elif op == "if" and arg and stack and pc in gate.alts and gate.ends[pc] < end:
                yes = depth(pc+1, gate.alts[pc], nesting+1)
                no = depth(gate.alts[pc]+1, gate.ends[pc], nesting+1)
                stack[-1] = 1 + max(stack[-1], yes, no)
                pc = gate.ends[pc]
            else:
                raise ValueError("invalid admission price")
            pc += 1
        if len(stack) != 1 or stack[0] > 512:
            raise ValueError("invalid admission price depth")
        return stack[0]

    depth(start, stop, 0)


def _chain_prices(gate, readers, pc, stop, lookup):
    # One handoff local plus the reader maximum when needed. Shared
    # prices occupy consecutive slots from arity before any helper runs.
    slots = gate.locals - (1 if readers == 1 else 2)
    if slots < gate.arity or gate.locals > 4096:
        raise ValueError("invalid chain gate locals")
    code = gate.code

    written = gate.arity
    deny = [("if", 0), ("i32.const", 0), ("return", 0), ("end", 0)]
    for grant in (1, 2):
        # Nested price comparisons return i32. The first void if ends
        # this group, even when it contains no assignments.
        try:
            end = code.index(("if", 0), pc, stop) - 1
        except ValueError:
            raise ValueError("missing chain admission guard") from None
        for i in range(pc, end):
            op, slot = code[i]
            if op == "local.set":
                if slot != written or written >= slots:
                    raise ValueError("out-of-order admission assignment")
                _price(gate, pc, i, written)
                pc = i + 1
                written += 1
        if code[pc] != ("local.get", grant) or code[end:end+5] != [("i32.lt_u", 0), *deny]:
            raise ValueError("invalid chain budget guard")
        _price(gate, pc+1, end, written)
        if grant == 1 and lookup and lookup["limit"] and lookup["stride"] > 1:
            # The first transfer is priced after the remaining pipeline.
            last = next((i for i in range(end-1, pc, -1) if code[i][0] == "i32.div_u"), None)
            # Independently written fixtures can charge a constant.
            constant = end == pc + 2 and code[pc+1][0] == "i32.const"
            if not constant and (last is None or code[last-1] != ("i32.const", lookup["stride"])):
                raise ValueError("lookup price divisor differs from record stride")
        pc = end + 5
    if written != slots:
        raise ValueError("missing admission assignment")
    if code[pc:stop] != [("local.get", 3), ("i32.eqz", 0), *deny]:
        raise ValueError("invalid chain frame guard")


def _lookup(code, name, index, length, base):
    """Recover repeated immediates and check the wrapper's entire record loop."""
    def stop(status):
        return [("if", 0), ("i32.const", status), ("return", 0), ("end", 0)]

    def field(which):
        return [("local.get", 0), ("i32.const", which), ("i32.add", 0),
                ("i32.const", 2), ("i32.shl", 0)]

    size = [("local.get", length), ("i32.const", "stride")]
    expected = [
        *size, ("i32.rem_u", 0), *size, ("i32.div_u", 0), ("i32.const", "limit"),
        ("i32.gt_u", 0), ("i32.or", 0), *stop(1),
        ("i32.const", 0), ("local.set", 0), ("block", 0), ("loop", 0),
        ("local.get", 0), ("local.get", length), ("i32.eq", 0), ("br_if", 1),
        ("local.get", 4), ("i32.eqz", 0), *stop(2),
        ("local.get", 4), ("i32.const", 1), ("i32.sub", 0), ("local.set", 4),
        *field("slot"), *field("key"), ("i32.load", base), ("call", index),
        ("i32.eqz", 0), *stop(5), ("i32.store", base),
        ("local.get", 0), ("i32.const", "stride"), ("i32.add", 0), ("local.set", 0),
        ("br", 0), ("end", 0), ("end", 0)]
    spec = {"name": name}
    if len(code) != len(expected):
        raise ValueError("invalid lookup loop length")
    for (op, arg), (want, value) in zip(code, expected):
        if isinstance(value, str):
            value = spec.setdefault(value, arg)
        if (op, arg) != (want, value):
            raise ValueError("invalid lookup loop")
    if not (0 <= spec["key"] < spec["stride"] <= 2**30 and
            0 <= spec["slot"] < spec["stride"] and 0 <= spec["limit"] <= 2**30):
        raise ValueError("invalid lookup record")
    return spec


def _chain_cuts(gate, helpers, readers, prices, ports, lookup, base):
    """Check every call and recover the cumulative external reader counts."""
    sites = [(pc, arg) for pc, (op, arg) in enumerate(gate.code)
             if op == "call" and not (lookup and arg == ports)]
    first = ports + int(bool(lookup)) + 1
    if ([i for _, i in sites] != list(range(first, first + len(helpers))) or
            (lookup and len(helpers) < 2)):
        raise ValueError("invalid chain call structure")

    # After the head length and four grants come consecutive slices of
    # external lengths and word parameters. Neither slice can be reused.
    cuts = []
    words = 4 + readers
    length, word = 5, words
    start = sites[0][0] - helpers[0].arity
    expected = []
    spec = None
    for (pc, i), fn in zip(sites, helpers):
        last = i == first + len(helpers) - 1
        calls = [arg for op, arg in fn.code if op == "call"]
        if calls != (list(range(ports)) if last else []):
            raise ValueError("invalid chain call structure")
        extra = gate.code[pc-fn.arity+5:pc]
        n = sum(slot < words for _, slot in extra)
        k = fn.arity - 5 - n
        args = [0 if i == first else gate.arity, 1, 2, 3, 4,
                *range(length, length+n), *range(word, word+k)]
        expected.extend(("local.get", slot) for slot in args)
        expected.append(("call", i))
        if not last:
            expected.extend([("local.set", gate.arity), ("i32.eqz", 0), ("if", 0),
                             ("i32.const", 1), ("return", 0), ("end", 0)])
        if lookup and i == first:
            block = gate.code[start+len(expected):sites[1][0]-helpers[1].arity]
            spec = _lookup(block, lookup, ports, gate.arity, base)
            expected.extend(block)
        length += n
        word += k
        cuts.append(length - 4)
    if start < 0 or length != words or word != gate.arity or gate.code[start:] != expected:
        raise ValueError("invalid chain forwarding")
    _chain_prices(gate, readers, prices, start, spec)
    return tuple(cuts), spec


def _buffers(helpers, low, gap, final, end):
    """Recover the alternating output regions, in bytes, from emitted offsets."""
    if not helpers:
        return ((low, end),)
    if len(helpers) % 2 == 0:
        high = final
    else:
        # Only the final address is exported. On an odd route it is the
        # low address. The other base appears in even helpers' stores and
        # in the next helpers' reads of the preceding output. Loads from
        # low in the latter are pending updates, not intermediate reads.
        if final != low:
            raise ValueError("invalid chain scratch offset")
        bases = {offset for fn in helpers[1::2] for op, offset in fn.code if op == "i32.store"}
        bases.update(offset for fn in helpers[2::2] for op, offset in fn.code
                     if op == "i32.load" and offset > low)
        if len(bases) > 1:
            raise ValueError("inconsistent intermediate offsets")
        # An unused upper region has no address in the listing.
        high = next(iter(bases), end)
    if high % 4 or not low + gap <= high <= end:
        raise ValueError("invalid chain scratch offset")
    return ((low, high), (high, end))


class Module:
    def __init__(self, binary):
        # Default wasm2wat validation rules out ill-typed stacks and branches.
        proc = subprocess.run(["wasm2wat", "--no-debug-names", "-"], input=binary,
                              capture_output=True, timeout=15)
        if proc.returncode:
            raise ValueError(proc.stderr.decode())
        text = re.sub(r"\s*\(;.*?;\)|;;.*$", "", proc.stdout.decode(), flags=re.M)
        types, imports, exports, funcs = [], [], set(), []
        scratch = lookup = None
        self.pages = 0
        for raw in text.strip().removesuffix(")").splitlines():
            line = raw.strip()
            if line == "(module":
                continue
            if line.startswith("(type "):
                types.append(line)
            elif imp := re.fullmatch(
                    r'\(import "lorenz" "([A-Za-z_][A-Za-z0-9_]*)" \(func \(type (\d+)\)\)\)', line):
                if lookup:
                    raise ValueError("lookup must be the final import")
                if types[int(imp[2])] == "(type (func (param i32) (result i32 i32)))":
                    lookup = imp[1]
                elif imp[2] != "0" or types[0] != "(type (func (param i32 i32) (result i32)))":
                    raise ValueError("invalid publication signature")
                imports.append(imp[1])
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
        entry = re.fullmatch(r'\(export "run(Bytes|ByteIn)?([1-9][0-9]*)?" \(func (\d+)\)\)', exports.pop())
        if self.chain and len(funcs) < 2:
            raise ValueError("expected a private helper")
        results = [1] + [2] * (len(funcs)-2) + [1] if self.chain else [1]
        self.ports = imports[:-1] if lookup else imports
        self.lookup = None
        if (not 1 <= len(self.ports) <= 16 or len(set(imports)) != len(imports) or
                (lookup and not self.chain) or
                not entry or entry[2] == "1" or int(entry[3]) != len(imports) or
                [f.results for f in funcs] != results or not self.pages):
            raise ValueError("expected a Lorenz publishing plugin")
        self.entry = "run" + (entry[1] or "") + (entry[2] or "")
        self.packed = entry[1] == "Bytes"
        self.byte_input = entry[1] == "ByteIn"
        if entry[1] and self.chain:
            raise ValueError("packed plugins require a single pass")
        self.itemsize = self.input_size = 1 if entry[1] else 4
        self.output_size = 1 if self.packed else 4
        self.functions = funcs
        gate = funcs[0]
        self.code = gate.code
        self.arity = gate.arity
        # The wrapper stays live while all helpers run sequentially.
        self.locals = gate.locals + max((f.locals for f in funcs[1:]), default=0)
        self.readers = int(entry[2] or 1)
        if self.arity < self.readers + 4:
            raise ValueError("too few parameters for reader lengths and grants")
        if self.readers > 1 and gate.locals == self.arity:
            raise ValueError("missing local for reader maximum")
        self.caps, self.shaped, prices = _input_caps(self.code, self.readers, gate.locals)
        self.input_limit = max(self.caps)
        self.offsets = list(accumulate((self.input_size*n for n in self.caps), initial=0))
        self.input_end = self.offsets.pop()
        low = self.input_end + (-self.input_end % self.output_size)
        if self.byte_input:
            # A trailing zero-capacity reader can share the scratch base.
            # Its byte load must be unreachable even when the bases coincide.
            valid = {("i32.load8_u", address) for address in self.offsets}
            valid.update((op, low) for op in WORDS)
            if any(op in MEMORY and (op, addr) not in valid for op, addr in self.code):
                raise ValueError("memory access width or base disagrees with the plugin export")
        elif any(op in (WORDS if self.packed else BYTES) for fn in funcs for op, _ in fn.code):
            raise ValueError("memory access width disagrees with the plugin export")
        end = 65536 * self.pages
        self.scratch = scratch if self.chain else low
        if max(low, self.scratch) > min(MASK, end):
            raise ValueError("input regions exceed memory")
        if self.chain:
            self.cuts, self.lookup = _chain_cuts(gate, funcs[1:], self.readers, prices,
                                                  len(self.ports), lookup, low)
        else:
            calls = [arg for op, arg in gate.code if op == "call"]
            # The original control-only fixtures have one unused import.
            if (calls or len(imports) > 1) and calls != list(range(len(imports))):
                raise ValueError("invalid publication call order")
            self.cuts = (self.readers,)
        self.cut = self.cuts[0]
        # A scalar reserves at least one input stride below the upper
        # buffer. With explicit capacities every odd pass may emit nothing.
        gap = 0 if self.shaped else self.input_size*self.input_limit
        self.buffers = _buffers(funcs[1:], low, gap, self.scratch, end)
        if self.shaped and self.chain:
            start = 0
            for i, (fn, stop) in enumerate(zip(funcs[1:], self.cuts)):
                base = self.buffers[i % 2][0]
                # Include the destination for guarded pending updates.
                allowed = {base, *self.offsets[start:stop]}
                if i:
                    allowed.add(self.buffers[(i-1) % 2][0])
                for op, offset in fn.code:
                    if op == "i32.load" and offset not in allowed:
                        raise ValueError("invalid pipeline input offset")
                    if op == "i32.store" and offset != base:
                        raise ValueError("invalid pipeline scratch offset")
                start = stop

    def run(self, words, args, accept=True, *, limit=None, reads=None, writes=None,
            pending=False, attempts=None, lookup=None, queries=None):
        """Use one flat vector or N vectors. Supply the raw guest arguments
        [length0, steps, cells, frames, calls, *other_lengths, *parameters].
        Supply a single boolean or a list of booleans in self.ports order.
        Pass a list as attempts to record each (port name, accepted) in order.
        A lookup takes a mapping or function of a key to an unsigned word
        or None for a miss. Pass queries to log (key, reply) in order.
        The reply "abort" stops on either kind of call. Both traces count
        attempts, including misses, refusals and aborts.
        Pass a list as reads to record each (reader, byte offset within reader).
        Reader self.readers + i denotes the retained output of helper i
        (numbered from zero), regardless of physical buffer reuse.
        Set pending=True for emitted updates. A guarded scratch read records
        (-1, absolute byte address). Pass a list as writes for the absolute
        byte address of every store, including appends and replacements.
        """
        if len(args) != self.arity or any(not isinstance(n, int) or not 0 <= n <= MASK for n in args):
            raise ValueError("expected unsigned plugin arguments")
        ports = len(self.ports)
        imports = ports + int(self.lookup is not None)
        replies = [accept] * ports if not isinstance(accept, list) else accept
        if len(replies) != ports or not all(isinstance(b, bool) or b == "abort" for b in replies):
            raise ValueError("expected one boolean reply per publication port")
        if lookup is None:
            lookup = {}
        query = lookup.get if isinstance(lookup, Mapping) else lookup
        if not callable(query):
            raise ValueError("expected a lookup mapping or function")
        memory = _Memory(self, words, args)
        sent = None
        next_port = queried = 0
        ops = peak = control = loads = stores = 0

        def execute(fn, params):
            nonlocal sent, next_port, queried, ops, peak, control, loads, stores
            filling = self.lookup is not None and fn is self.functions[0]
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
                elif op in ("i32.load", "i32.load8_u"):
                    loads += 1
                    if writeback is not None:
                        raise ValueError("nested load during pending update")
                    if filling:
                        memory.field(self.lookup, queried, "key", arg, stack[-1])
                    # At zero stride a zero-width destination can share
                    # the previous reader's base. It has no update sites.
                    if pending and arg == memory.base and memory.base < memory.store_end:
                        cur, store = fn.update_site(pc)
                        count, mark = slots[fn.count], slots[fn.count+1]
                        if store is not None:
                            writeback = store, stack[-1], count, mark
                        stack[-1] = memory.load_pending(stack[-1], mark, slots[cur], count, reads)
                    else:
                        stack[-1] = memory.load(stack[-1], arg, reads)
                elif op in ("i32.store", "i32.store8"):
                    if sent is not None:
                        raise ValueError("store after publication attempt")
                    stores += 1
                    value, address = stack.pop(), stack.pop()
                    if filling:
                        memory.field(self.lookup, queried-1, "slot", arg, address)
                        struct.pack_into("<I", memory.intermediate, address, value)
                    elif writeback is not None:
                        if (pc, address, slots[fn.count], slots[fn.count+1]) != writeback:
                            raise ValueError("pending update changed address or bounds")
                        writeback = None
                    elif pending and (arg != memory.base or address != self.output_size*slots[fn.count]):
                        raise ValueError("expected append at scratch counter")
                    if not filling:
                        memory.store(address + arg, value)
                    if writes is not None:
                        writes.append(address + arg)
                elif op == "call" and arg >= imports:
                    helper = self.functions[arg-imports]
                    if labels or len(stack) != helper.arity:
                        raise ValueError("unexpected stack at helper call")
                    stack = execute(helper, stack)
                    if helper.results == 2:
                        memory.seal(stack[-1])
                elif op == "call" and arg == ports:
                    queried += 1
                    if not filling or slots[4] + queried != args[4]:
                        raise ValueError("unfunded lookup attempt")
                    key = stack.pop()
                    try:
                        value = query(key)
                    except Exception:
                        value = "abort"
                    if queries is not None:
                        queries.append((key, value))
                    if value == "abort":
                        raise _Abort
                    if value is not None and (type(value) is not int or not 0 <= value <= MASK):
                        raise ValueError("expected unsigned lookup reply")
                    stack.extend((value or 0, int(value is not None)))
                elif op == "call":
                    if arg != next_port or (arg and replies[arg-1]):
                        raise ValueError("unexpected publication attempt")
                    if imports > 1 and queried + arg >= args[4]:
                        raise ValueError("unfunded publication attempt")
                    length, offset = stack.pop(), stack.pop()
                    if sent is None:
                        sent = memory.publish(offset, length)
                    elif offset != memory.scratch or length != len(sent):
                        raise ValueError("publication payload changed")
                    if attempts is not None:
                        attempts.append((self.ports[arg], replies[arg]))
                    if replies[arg] == "abort":
                        raise _Abort
                    next_port += 1
                    stack.append(int(replies[arg]))
                else:
                    b, a = stack.pop(), stack.pop()
                    stack.append(BINARY[op](a, b) & MASK)
                peak = max(peak, len(stack))
                pc += 1
            if writeback is not None:
                raise ValueError("missing pending update store")
            return stack[-fn.results:]

        try:
            status, = execute(self.functions[0], args)
        except _Abort:
            status = None
        return Result(status, sent, ops, peak, control, loads, stores)
