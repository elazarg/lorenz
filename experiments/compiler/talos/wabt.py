"""Measure actual wasm-interp visits using a temporary instrumented copy."""
import re
import struct
import subprocess
from typing import NamedTuple

from plugin_meter import Result


# Log the address and count, then the index and value of each published word.
HOST = """
(func $publish (param i32 i32) (result i32) (local i32)
  local.get 0 local.get 1 call 0
  block loop
    local.get 2 local.get 1 i32.ge_u br_if 1
    local.get 2
    local.get 0 local.get 2 i32.const 2 i32.shl i32.add i32.load
    call 0
    local.get 2 i32.const 1 i32.add local.set 2 br 0
  end end
  i32.const {ack})
"""


def instrument(wat):
    # wasm-interp lowers control flow into its own jumps. Insert a neutral
    # marker at each original opcode so we can observe visits and depth.
    # Plugins are i32-only. i64 markers cannot collide with a guest constant.
    assert "i64.const" not in wat
    lines, depth = [], 0
    for line in wat.strip()[:-1].splitlines():
        if line.strip().startswith("(import "):
            line = '(import "host" "print" (func (param i32 i32)))'
        elif line.startswith("    ") and not line.strip().startswith("("):
            op = line.split()[0].rstrip(")")
            if op == "end":
                depth -= 1
            elif op != "else":
                depth += op in ("block", "loop", "if")
                lines.append(f"i64.const {depth} drop")
            if op == "call":
                assert line.strip() == "call 0"
                line = "call $publish"
        lines.append(line)
    assert depth == 0
    return "\n".join(lines)


class Observation(NamedTuple):
    result: Result
    reads: list[int]
    writes: list[tuple[int, int]]
    tees: list[tuple[int, int]]
    slots: list[int]


def replay(code, sources, params, ack, meter):
    wat = code + HOST.format(ack=int(ack))
    for i, xs in enumerate(sources):
        assert len(xs) <= meter.input_limit
        raw = struct.pack(f"<{len(xs)}I", *xs)
        image = "".join(f"\\{x:02x}" for x in raw)
        wat += f'(data (i32.const {4 * i * meter.input_limit}) "{image}")'
    binary = subprocess.check_output(["wat2wasm", "-", "--output=-"], input=(wat + ")").encode(), timeout=10)
    flags = [flag for x in params for flag in ("-a", f"i32:{x}")]
    entry = "run" if meter.readers == 1 else f"run{meter.readers}"
    trace = subprocess.check_output(["wasm-interp", "-", "--trace", "--host-print", "-r", entry, *flags],
                                    input=binary, timeout=20).decode()
    reply = trace.rstrip().rsplit(" => ", 1)[-1]
    assert reply.startswith("i32:"), reply  # WABT can exit zero on a Wasm trap.
    logs = re.findall(r"called host host.print\(i32:(\d+), i32:(\d+)\)", trace)
    sent = None
    if logs:
        assert logs[0] == (str(meter.scratch), str(len(logs) - 1))
        assert all(int(i) == j for j, (i, _) in enumerate(logs[1:]))
        sent = [int(x) for _, x in logs[1:]]
    # Use only the exported function's frame. V before the first marker is its local slot count.
    visits = re.findall(r"^#0\.\s+\d+: V:(\d+)\s*\| i64\.const (\d+)$", trace, re.M)
    assert int(visits[0][0]) == meter.locals
    stack = max(int(h) for h, _ in visits) - meter.locals
    control = max(int(marker) for _, marker in visits)
    reads = re.findall(r"^#0\..*?\| i32\.load \$0:(\d+)\+\$(\d+)$", trace, re.M)
    writes = re.findall(r"^#0\..*?\| i32\.store \$0:(\d+)\+\$(\d+), (\d+)$", trace, re.M)
    # WABT prints a stack-relative local index, measured before the pop.
    slots = params + [0] * (meter.locals - len(params))
    tees = []
    changes = re.findall(r"^#0\.\s+\d+: V:(\d+)\s*\| local\.(set|tee) \$(\d+), (\d+)$", trace, re.M)
    for height, op, index, value in changes:
        slot = int(height) - int(index)
        assert 0 <= slot < len(slots)
        slots[slot] = int(value)
        if op == "tee":
            tees.append((slot, int(value)))
    result = Result(int(reply[4:]), sent, len(visits), stack, control, len(reads), len(writes))
    return Observation(result, [int(a) + int(b) for a, b in reads],
                       [(int(a) + int(b), int(v)) for a, b, v in writes], tees, slots)
