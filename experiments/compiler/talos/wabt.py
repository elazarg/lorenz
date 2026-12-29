"""Measure actual wasm-interp visits using a temporary instrumented copy."""
import re
import struct
import subprocess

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
    assert all(int(x) < 1000000 for x in re.findall(r"i32.const (-?\d+)", wat))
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
                lines.append(f"i32.const {1000000 + depth} drop")
            if op == "call":
                assert line.strip() == "call 0"
                line = "call $publish"
        lines.append(line)
    assert depth == 0
    return "\n".join(lines)


def replay(code, xs, args, ack, scratch, slots, written):
    raw = struct.pack(f"<{len(xs)}I", *xs)
    image = "".join(f"\\{x:02x}" for x in raw)
    wat = code + HOST.format(ack=int(ack)) + f'(data (i32.const 0) "{image}"))'
    binary = subprocess.check_output(["wat2wasm", "-", "--output=-"], input=wat.encode(), timeout=10)
    flags = [flag for x in [len(xs), *args] for flag in ("-a", f"i32:{x}")]
    trace = subprocess.check_output(["wasm-interp", "-", "--trace", "--host-print", "-r", "run", *flags],
                                    input=binary, timeout=20).decode()
    reply = trace.rstrip().rsplit(" => ", 1)[-1]
    assert reply.startswith("i32:"), reply  # WABT can exit zero on a Wasm trap.
    logs = re.findall(r"called host host.print\(i32:(\d+), i32:(\d+)\)", trace)
    sent = None
    if logs:
        assert logs[0] == (str(scratch), str(len(logs) - 1))
        assert all(int(i) == j for j, (i, _) in enumerate(logs[1:]))
        sent = [int(x) for _, x in logs[1:]]
    # Use only run's frame. V before the first marker is its local slot count.
    visits = re.findall(r"^#0\.\s+\d+: V:(\d+)\s*\| i32.const (1\d{6})$", trace, re.M)
    assert int(visits[0][0]) == slots
    stack = max(int(h) for h, _ in visits) - slots
    control = max(int(marker) for _, marker in visits) - 1000000
    reads = re.findall(r"^#0\..*?\| i32\.load \$0:(\d+)\+\$(\d+)$", trace, re.M)
    writes = re.findall(r"^#0\..*?\| i32\.store \$0:(\d+)\+\$(\d+), (\d+)$", trace, re.M)
    assert all(int(a) + int(b) == 4*i for i, (a, b) in enumerate(reads))
    assert all(int(a) + int(b) == scratch + 4*i for i, (a, b, _) in enumerate(writes))
    assert [int(x) for _, _, x in writes] == written
    return Result(int(reply[4:]), sent, len(visits), stack, control, len(reads), len(writes))
