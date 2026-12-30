"""Read an integer Wasm entry, retaining instruction boundaries and branch targets."""
from dataclasses import dataclass
import subprocess


class Refused(Exception):
    """No result. Never continue with a partial bound."""


def need(prop, reason):
    if not prop:
        raise Refused(reason)


class Reader:
    def __init__(self, data):
        self.data, self.pos = data, 0

    def more(self):
        return self.pos < len(self.data)

    def take(self, n):
        need(n <= len(self.data) - self.pos, "truncated binary")
        start = self.pos
        self.pos += n
        return self.data[start:self.pos]

    def byte(self):
        return self.take(1)[0]

    def leb(self, signed=False):
        x = 0
        for shift in range(0, 70, 7):
            b = self.byte()
            x |= (b & 127) << shift
            if b < 128:
                return x - (1 << (shift + 7)) if signed and (b & 64) else x
        raise Refused("bad LEB")

    def blob(self):
        return self.take(self.leb())

    def repeat(self):
        return range(self.leb())

    def width(self):
        tag = self.byte()
        need(tag in (0x7f, 0x7e), "non-integer value")
        return 32 if tag == 0x7f else 64


@dataclass
class Op:
    tag: int
    arg: int = 0
    target: int = -1
    stop: int = -1


@dataclass
class Entry:
    params: tuple
    widths: tuple
    imports: list
    globals: list
    code: list


def decode(data):
    need(len(data) <= 65536, "module size")
    p = subprocess.run(["wasm-validate", "-"], input=data, capture_output=True, timeout=5)
    need(p.returncode == 0, "WABT rejected the module")
    src = Reader(data)
    need(src.take(8) == b"\0asm\1\0\0\0", "header")
    sections = {}
    while src.more():
        tag = src.byte()
        section = Reader(src.blob())
        if tag:
            sections[tag] = section

    def section(i):
        return sections.get(i, Reader(b"\0"))

    r = section(1)
    types = []
    for _ in r.repeat():
        need(r.byte() == 0x60, "function type")
        types.append((tuple(r.width() for _ in r.repeat()), tuple(r.width() for _ in r.repeat())))
    r = section(2)
    imports = []
    for _ in r.repeat():
        r.blob()
        r.blob()
        need(r.byte() == 0, "non-function import")
        imports.append(types[r.leb()])
    r = section(3)
    functions = [types[r.leb()] for _ in r.repeat()]
    r = section(6)
    widths = []
    for _ in r.repeat():
        widths.append(r.width())
        r.byte()
        need(r.byte() in (0x41, 0x42), "global initializer")
        r.leb(True)
        need(r.byte() == 11, "global initializer expression")
    r = section(7)
    index = -1
    for _ in r.repeat():
        name, kind, number = r.blob(), r.byte(), r.leb()
        if name == b"run" and kind == 0:
            index = number - len(imports)
    need(0 <= index < len(functions), "missing defined run export")
    params, results = functions[index]
    need(params and params[0] == 32 and results == (32,), "run signature")
    r = section(10)
    need(r.leb() == len(functions), "function count")
    for _ in range(index):
        r.blob()
    body = Reader(r.blob())
    slots = list(params)
    for _ in body.repeat():
        n = body.leb()
        need(len(slots) + n <= 128, "too many locals")
        slots.extend([body.width()] * n)
    return Entry(params, tuple(slots), imports, widths, instructions(body, len(imports)))


def instructions(r, imported):
    code, labels, pending = [], [], []
    while r.more():
        i, b = len(code), r.byte()
        need(i < 4096, "function too large")
        op = Op(b)
        code.append(op)
        if b in (2, 3, 4):
            need(r.byte() == 0x40 and len(labels) < 64, "unsupported label")
            labels.append(i)
        elif b == 5:
            code[labels[-1]].target = i + 1
            pending.append((op, labels[-1]))
        elif b == 11:
            if not labels:
                need(not r.more(), "trailing bytes")
                break
            opener = code[labels.pop()]
            opener.stop = i + 1
            if opener.tag == 4 and opener.target == -1:
                opener.target = i + 1
        elif b in (12, 13):
            depth = r.leb()
            need(depth < len(labels), "branch to function label")
            label = labels[-depth-1]
            if code[label].tag == 3:
                op.target = label + 1
            else:
                pending.append((op, label))
        elif b == 16:
            op.arg = r.leb()
            need(op.arg < imported, "internal call")
        elif 32 <= b <= 36:
            op.arg = r.leb()
        elif 40 <= b <= 62:
            need(b not in (42, 43, 56, 57), "non-integer memory access")
            r.leb()
            r.leb()
        elif b in (65, 66):
            op.arg = r.leb(True)
        else:
            need(b in (0, 1, 15, 26, 27, 167, 172, 173) or
                 69 <= b <= 90 or 103 <= b <= 138 or 192 <= b <= 196,
                 f"unsupported opcode {b:x}")
    for op, label in pending:
        op.target = code[label].stop
    need(not labels and code and code[-1].tag == 11, "unterminated function")
    return code
