"""Measure actual wasm-interp visits using a temporary instrumented copy."""
import re
import struct
import subprocess
from typing import NamedTuple

from plugin_meter import Result


# Log the address and count, then the index and value of each published element.
HOST = """
(func $publish (param i32 i32) (result i32) (local i32)
  local.get 0 local.get 1 call 0
  block loop
    local.get 2 local.get 1 i32.ge_u br_if 1
    local.get 2
    local.get 0 local.get 2 {load}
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
    function = pending = 0
    for line in wat.strip()[:-1].splitlines():
        if line.strip().startswith("(import "):
            line = '(import "host" "print" (func (param i32 i32)))'
        elif line.startswith("  (func "):
            function += 1
            if function > 1:
                pending = line.partition("(param ")[2].partition(")")[0].count("i32")
        elif line.startswith("    ") and not line.strip().startswith("("):
            # Expose the helper's actual arguments in the trace before its
            # first marker. Reading a local and dropping the test is neutral.
            for i in range(pending):
                lines.append(f"local.get {i} i32.eqz drop")
            pending = 0
            op = line.split()[0].rstrip(")")
            if op == "end":
                depth -= 1
            elif op != "else":
                depth += op in ("block", "loop", "if")
                lines.append(f"i64.const {depth} drop")
            if op == "call" and line.strip() == "call 0":
                line = "call $publish"
        lines.append(line)
    assert depth == 0
    return "\n".join(lines)


class Observation(NamedTuple):
    result: Result
    reads: list[int]
    writes: list[tuple[int, int]]
    tees: list[tuple[int, int]]
    slots: list[list[int]]  # entry, then each private activation in order
    handoff: list[int]  # validity flag and retained length per producer reached
    ends: list[tuple[int, int]]  # cumulative reads and writes after each frame


def replay(code, sources, params, ack, meter, seed=()):
    load = "i32.add i32.load8_u" if meter.packed else "i32.const 2 i32.shl i32.add i32.load"
    wat = code + HOST.format(ack=int(ack), load=load)
    regions = list(zip(meter.offsets, sources, strict=True))
    assert all(len(xs) <= cap for xs, cap in zip(sources, meter.caps, strict=True))
    if seed:
        regions.append((meter.buffers[0][0], seed))
    for address, xs in regions:
        raw = bytes(xs) if meter.packed else struct.pack(f"<{len(xs)}I", *xs)
        image = "".join(f"\\{x:02x}" for x in raw)
        wat += f'(data (i32.const {address}) "{image}")'
    binary = subprocess.check_output(["wat2wasm", "-", "--output=-"], input=(wat + ")").encode(), timeout=10)
    flags = [flag for x in params for flag in ("-a", f"i32:{x}")]
    entry = "runBytes" if meter.packed else "run"
    if meter.readers > 1:
        entry += str(meter.readers)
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
    # A private call suspends the wrapper and enters WABT frame #1.
    # Split on actual call sites. The reporting host is never a guest frame.
    frames, handoff = [(trace, params)], []
    if meter.chain:
        parts = re.split(r"^#0\..*?\| call \$(\d+)$", trace, flags=re.M)
        for index, body in zip(parts[1::2], parts[2::2], strict=True):
            assert int(index) == len(frames) + 1 <= len(meter.functions)
            probe = body.partition("| i64.const ")[0]
            args = re.findall(r"^#1\..*?\| i32\.eqz (\d+)$", probe, re.M)
            frames.append((body, list(map(int, args))))
            if int(index) < len(meter.functions):
                # The wrapper consumes the returned length first, then
                # tests the flag. Both instructions print their operands.
                saved = re.findall(r"^#0\..*?\| local\.set \$\d+, (\d+)$", body, re.M)
                flags = re.findall(r"^#0\..*?\| i32\.eqz (\d+)$", body, re.M)
                assert len(saved) == len(flags) == 1
                handoff.extend([int(flags[0]), int(saved[0])])

    ops = stack = control = 0
    reads, writes, tees, slots, ends = [], [], [], [], []
    for i, (body, args) in enumerate(frames):
        fn = meter.functions[i]
        assert len(args) == fn.arity
        # WABT reports a shared value stack, including the suspended
        # caller's slots. The wrapper has no memory accesses or tees.
        base = meter.functions[0].locals if i else 0
        tag = rf"^#{int(i > 0)}\."
        visits = re.findall(tag + r"\s+\d+: V:(\d+)\s*\| i64\.const (\d+)$", body, re.M)
        assert int(visits[0][0]) == base + fn.locals
        ops += len(visits)
        stack = max(stack, max(int(h) for h, _ in visits) - base - fn.locals)
        control = max(control, max(int(marker) for _, marker in visits))
        load, store = ("load8_u", "store8") if meter.packed else ("load", "store")
        reads.extend(re.findall(tag + rf".*?\| i32\.{load} \$0:(\d+)\+\$(\d+)$", body, re.M))
        writes.extend(re.findall(tag + rf".*?\| i32\.{store} \$0:(\d+)\+\$(\d+), (\d+)$", body, re.M))
        # WABT prints a stack-relative local index, measured before the pop.
        frame = args + [0] * (fn.locals - fn.arity)
        changes = re.findall(tag + r"\s+\d+: V:(\d+)\s*\| local\.(set|tee) \$(\d+), (\d+)$", body, re.M)
        for height, op, index, value in changes:
            slot = int(height) - int(index) - base
            assert 0 <= slot < len(frame)
            frame[slot] = int(value)
            if op == "tee":
                tees.append((slot, int(value)))
        slots.append(frame)
        ends.append((len(reads), len(writes)))
    result = Result(int(reply[4:]), sent, ops, stack, control, len(reads), len(writes))
    mask = (1 << (8*meter.itemsize)) - 1
    return Observation(result, [int(a) + int(b) for a, b in reads],
                       [(int(a) + int(b), int(v) & mask) for a, b, v in writes],
                       tees, slots, handoff, ends)
