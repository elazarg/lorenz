"""Ask LLVM for an implementation of a Lorenz word function.

The proposal generator is outside the proof. Only 'lorenz certify' can admit
its result. lower_wasm also serves other targets needing pure LLVM i32 IR.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


LORENZ = ".lake/build/bin/lorenz"
MAGIC = b"\0asm\x01\0\0\0"
EXPORT = b"\x01\x03run\x00\x00"
FUNCTION = b"\x01\x00"
MAX_BODY = 256 * 1024


@dataclass(frozen=True)
class WordIR:
    ir: str
    args: tuple[str, ...]
    wasm: bytes

    @property
    def arity(self) -> int:
        return len(self.args)


def _run(cmd, data=None):
    try:
        result = subprocess.run(cmd, input=data, capture_output=True, timeout=60)
    except (OSError, subprocess.TimeoutExpired) as exc:
        raise ValueError(f"cannot run {cmd[0]}: {exc}") from exc
    if result.returncode:
        msg = result.stderr.decode("utf-8", "replace").strip()
        raise ValueError(msg or f"{cmd[0]} failed with status {result.returncode}")
    return result.stdout


class _Reader:
    def __init__(self, data):
        self.data = data
        self.pos = 0

    def take(self, n):
        start = self.pos
        self.pos += n
        if self.pos > len(self.data):
            raise ValueError("truncated WebAssembly")
        return self.data[start:self.pos]

    def byte(self):
        return self.take(1)[0]

    def leb(self, signed=False):
        n = 0
        for shift in range(0, 35, 7):
            b = self.byte()
            n |= (b & 127) << shift
            if b < 128:
                if signed and b & 64:
                    n -= 1 << (shift + 7)
                lo, hi = (-2**31, 2**31) if signed else (0, 2**32)
                if lo <= n < hi:
                    return n
                break
        raise ValueError("invalid LEB32")

    def done(self):
        return self.pos == len(self.data)


def _sections(data):
    src = _Reader(data)
    if src.take(8) != MAGIC:
        raise ValueError("expected WebAssembly version 1")
    while not src.done():
        yield src.byte(), src.take(src.leb())


def _body(code):
    r = _Reader(code)
    if r.leb() != 1:
        raise ValueError("expected a single function")
    body = r.take(r.leb())
    if not r.done() or len(body) > MAX_BODY:
        raise ValueError("invalid or oversized word body")
    return body


def _signature(arity):
    return b"\x01\x60" + bytes([arity]) + b"\x7f" * arity + b"\x01\x7f"


_CMPS = {0x46: "eq", 0x47: "ne", 0x49: "ult", 0x4B: "ugt", 0x4D: "ule", 0x4F: "uge"}
_OPS = {0x6A: "add", 0x6B: "sub", 0x6C: "mul", 0x6E: "udiv", 0x70: "urem",
        0x71: "and", 0x72: "or", 0x73: "xor", 0x74: "shl", 0x76: "lshr"}


class _IR:
    def __init__(self):
        self.lines = []

    def emit(self, instruction):
        var = f"%v{len(self.lines)}"
        self.lines.append(f"  {var} = {instruction}")
        return var

    def choose(self, condition, yes, no):
        test = self.emit(f"icmp ne i32 {condition}, 0")
        return self.emit(f"select i1 {test}, i32 {yes}, i32 {no}")

    def binary(self, opcode, x, y):
        if opcode in _CMPS:
            flag = self.emit(f"icmp {_CMPS[opcode]} i32 {x}, {y}")
            return self.emit(f"zext i1 {flag} to i32")
        op = _OPS[opcode]
        # Speculate both arms of pure conditionals. No instruction in an
        # unchosen arm may produce poison or introduce undefined behavior.
        if op in ("shl", "lshr"):
            y = self.emit(f"and i32 {y}, 31")
        if op in ("udiv", "urem"):
            y = self.choose(y, y, "1")
        return self.emit(f"{op} i32 {x}, {y}")


def lower_wasm(data: bytes) -> WordIR:
    """Lower already certified Lorenz word bytes. No LLVM tools needed here.

    The function is target-independent, alwaysinline and called @word.
    Its callers supply i32 values. The original wasm is kept for replay.
    """
    if len(data) > MAX_BODY + 256:
        raise ValueError("oversized word module")
    sections = list(_sections(data))
    if [k for k, _ in sections] != [1, 3, 7, 10]:
        raise ValueError("expected a standalone Lorenz word module")
    (_, sig), (_, fn), (_, exports), (_, code) = sections
    if len(sig) < 3 or sig[2] > 64 or sig != _signature(sig[2]) or fn != FUNCTION or exports != EXPORT:
        raise ValueError("unexpected Lorenz word ABI")
    arity = sig[2]
    args = tuple(f"%arg{i}" for i in range(arity))
    locals_ = list(args)
    body = _Reader(_body(code))
    groups = body.leb()
    count = body.leb() if groups else 0
    if groups > 1 or arity + count > 4096 or (groups and (body.byte() != 0x7F or not count)):
        raise ValueError("expected a single group of i32 locals")

    ir = _IR()
    stack, labels = [], []
    assignments = 0

    def pop():
        if not stack:
            raise ValueError("word operand underflow")
        return stack.pop()

    while not body.done():
        opcode = body.byte()
        if opcode == 0x41:
            stack.append(str(body.leb(signed=True)))
        elif opcode == 0x20:
            index = body.leb()
            if index >= len(locals_):
                raise ValueError("uninitialized local")
            stack.append(locals_[index])
        elif opcode == 0x21:
            index = body.leb()
            assignments += 1
            if (labels or len(stack) != 1 or assignments > 4096
                    or index > len(locals_) or index >= arity + count):
                raise ValueError("invalid word assignment")
            # Earlier LLVM values keep their SSA names when a slot is recycled.
            if index == len(locals_):
                locals_.append(pop())
            else:
                locals_[index] = pop()
        elif opcode == 0x45:
            stack.append(ir.binary(0x46, pop(), "0"))
        elif opcode in _CMPS or opcode in _OPS:
            y, x = pop(), pop()
            stack.append(ir.binary(opcode, x, y))
        elif opcode == 0x1B:
            condition, no, yes = pop(), pop(), pop()
            stack.append(ir.choose(condition, yes, no))
        elif opcode == 0x04:
            if body.byte() != 0x7F or len(labels) >= 512:
                raise ValueError("invalid i32 if")
            condition = pop()
            labels.append((stack, condition, None))
            stack = []
        elif opcode == 0x05:
            if len(stack) != 1 or not labels or labels[-1][2] is not None:
                raise ValueError("invalid i32 else")
            saved, cond, _ = labels.pop()
            labels.append((saved, cond, pop()))
        elif opcode == 0x0B:
            if len(stack) != 1 or not labels or labels[-1][2] is None:
                raise ValueError("invalid i32 end")
            no = pop()
            stack, cond, yes = labels.pop()
            stack.append(ir.choose(cond, yes, no))
        elif opcode == 0x0F:
            if (len(stack) != 1 or labels or len(locals_) != arity + count
                    or body.byte() != 0x0B or not body.done()):
                raise ValueError("invalid word return")
            params = ", ".join(f"i32 {a}" for a in args)
            lines = [f"define i32 @word({params}) alwaysinline {{", *ir.lines,
                     f"  ret i32 {pop()}", "}"]
            return WordIR("\n".join(lines) + "\n", args, data)
        else:
            raise ValueError(f"unsupported opcode {opcode:#x}")
    raise ValueError("missing word return")


def lower_word(source: Path | str, name: str, *, lorenz: Path | str = LORENZ, baseline: bool = False) -> WordIR:
    """Compile with Lorenz, then lower the exact verified bytes to LLVM IR."""
    with TemporaryDirectory() as tmp:
        wasm = Path(tmp) / "word.wasm"
        flags = ["--baseline"] if baseline else []
        _run([lorenz, "compile", source, wasm, "--word", name, *flags])
        return lower_wasm(wasm.read_bytes())


def _u32(size):
    out = bytearray()
    while size >= 128:
        out.append(128 | (size & 127))
        size >>= 7
    out.append(size)
    return bytes(out)


def _sized(data):
    return _u32(len(data)) + data


def _fresh_slots(body, arity):
    # Only straight-line arithmetic. Keep the operands as slices of
    # pending postfix code. A write materializes just the top operand in
    # a fresh local. Older stack entries already refer to their old slots.
    src = _Reader(body)
    groups = src.leb()
    count = src.leb() if groups else 0
    if groups > 1 or (groups and src.byte() != 0x7F):
        return body
    names = {i: i for i in range(arity)}
    pending, writes = bytearray(), bytearray()
    marks = []
    next_slot = arity
    while not src.done():
        start = src.pos
        op = src.byte()
        if op == 0x20:
            i = src.leb()
            if i not in names:
                return body
            marks.append(len(pending))
            pending += b"\x20" + _u32(names[i])
        elif op == 0x41:
            src.leb(signed=True)
            marks.append(len(pending))
            pending += body[start:src.pos]
        elif op in (0x21, 0x22):  # local.set or local.tee
            i = src.leb()
            if not marks or i >= arity + count or next_slot >= 4096:
                return body
            a = marks.pop()
            writes += pending[a:] + b"\x21" + _u32(next_slot)
            del pending[a:]
            names[i] = next_slot
            if op == 0x22:
                marks.append(a)
                pending += b"\x20" + _u32(next_slot)
            next_slot += 1
        elif op in _CMPS or op in _OPS or op in (0x45, 0x1B):
            n = 3 if op == 0x1B else 1 if op == 0x45 else 2
            if len(marks) < n:
                return body
            del marks[len(marks) - n + 1:]
            pending.append(op)
        elif op in (0x0B, 0x0F):
            if op == 0x0F and src.byte() != 0x0B:
                return body
            if len(marks) != 1 or not src.done():
                return body
            locals_ = b"\x01" + _u32(next_slot - arity) + b"\x7f" if writes else b"\x00"
            return locals_ + writes + pending + b"\x0b"
        else:
            return body
    return body


def _standalone(obj, arity):
    # Only copy the body. LLVM's unused memory import, linker metadata
    # and feature sections are not part of the Lorenz word ABI. The validator
    # will reject references to memory, globals or any other functions.
    sections = [(n, s) for n, s in _sections(obj) if n in (1, 3, 10)]
    if [n for n, _ in sections] != [1, 3, 10]:
        raise ValueError("LLVM produced an unexpected object layout")
    (_, sig), (_, fn), (_, code) = sections
    if sig != _signature(arity) or fn != FUNCTION:
        raise ValueError("LLVM changed the function signature")
    body = _fresh_slots(_body(code), arity)
    if body[-1:] != b"\x0b":
        raise ValueError("missing LLVM function end")
    # LLVM uses fall-through, Lorenz requires an explicit return.
    result = b"\x01" + _sized(body[:-1] + b"\x0f\x0b")
    return (MAGIC + b"\x01" + _sized(sig) + b"\x03" + _sized(fn)
            + b"\x07" + _sized(EXPORT) + b"\x0a" + _sized(result))


def propose(word: WordIR, *, opt="opt-21", llc="llc-21") -> bytes:
    """Return an untrusted candidate. The caller must independently certify it."""
    optimized = _run([opt, "-passes=default<O2>", "-o", "-", "-"], word.ir.encode())
    obj = _run([llc, "-mtriple=wasm32-unknown-unknown", "-O2", "-filetype=obj",
                "-o", "-", "-"], optimized)
    return _standalone(obj, word.arity)


def main():
    parser = argparse.ArgumentParser(description="Generate a Lorenz word candidate with LLVM and certify the bytes.")
    parser.add_argument("source", type=Path)
    parser.add_argument("name")
    parser.add_argument("output", type=Path)
    parser.add_argument("--lorenz", default=LORENZ, help="Lorenz executable")
    parser.add_argument("--opt", default="opt-21", help="LLVM optimizer executable")
    parser.add_argument("--llc", default="llc-21", help="LLVM code generator executable")
    parser.add_argument("--baseline", action="store_true", help="start from Lorenz's baseline lowering")
    parser.add_argument("--suggest", action="store_true", help="recover checked Lorenz source clauses")
    caps = ("ops", "bytes", "stack", "control", "locals", "pages", "result")
    for cap in caps:
        parser.add_argument("--" + cap, action="append", type=int, default=[], metavar="N")
    args = parser.parse_args()
    limits = [t for k in caps for n in getattr(args, k) for t in ("--" + k, str(n))]
    if args.suggest:
        limits.append("--suggest")
    try:
        word = lower_word(args.source, args.name, lorenz=args.lorenz, baseline=args.baseline)
        candidate = propose(word, opt=args.opt, llc=args.llc)
        with TemporaryDirectory() as tmp:
            test = Path(tmp) / "candidate.wasm"
            test.write_bytes(candidate)
            report = _run([args.lorenz, "certify", args.source, test, "--word", args.name, *limits])
        with args.output.open("xb") as out:
            out.write(candidate)
        print(report.decode().strip())
        return 0
    except (ValueError, OSError) as error:
        print(error, file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
