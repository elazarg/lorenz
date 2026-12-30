"""Measure actual wasm-interp visits using a temporary instrumented copy."""
import re
import struct
import subprocess
from typing import NamedTuple

from plugin_meter import Result


# Log the port and reply, the address and count, then each element.
HOST = """
(func $service{port} (param i32 i32) (result i32) (local i32)
  i32.const {port} i32.const {ack} call 0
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


def lookup_host(index, table):
    """Respond to the key on the guest stack, logging both returned words."""
    wat = f"""(func $service{index} (param i32) (result i32 i32)
        i32.const {index} local.get 0 call 0"""
    for k, v in table.items():
        wat += f"""
        local.get 0 i32.const {k} i32.eq if
          i32.const {v} i32.const 1 call 0
          i32.const {v} i32.const 1 return
        end"""
    return wat + """
        i32.const 0 i32.const 0 call 0
        i32.const 0 i32.const 0)"""


def instrument(wat):
    # wasm-interp lowers control flow into its own jumps. Insert a neutral
    # marker at each original opcode so we can observe visits and depth.
    # Plugins are i32-only. i64 markers cannot collide with a guest constant.
    assert "i64.const" not in wat
    lines, depth = [], 0
    function = pending = ports = 0
    for line in wat.strip()[:-1].splitlines():
        if line.strip().startswith("(import "):
            # Preserve the index of every guest function.
            ports += 1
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
            if op == "call" and (i := int(line.split()[1].rstrip(")"))) < ports:
                line = f"call $service{i}"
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
    attempts: list[tuple[str, bool]]
    queries: list[tuple[int, int | None]]


def replay(code, sources, params, ack, meter, seed=(), table=None):
    load = "i32.add i32.load8_u" if meter.packed else "i32.const 2 i32.shl i32.add i32.load"
    replies = [ack] if isinstance(ack, bool) else ack
    assert len(replies) == len(meter.ports)
    wat = code + "".join(HOST.format(port=i, ack=int(a), load=load) for i, a in enumerate(replies))
    if meter.lookup:
        wat += lookup_host(len(replies), table)
    regions = [(off, xs, meter.input_size) for off, xs in zip(meter.offsets, sources, strict=True)]
    assert all(len(xs) <= cap for xs, cap in zip(sources, meter.caps, strict=True))
    base = meter.buffers[0][0]
    if base > meter.input_end:
        regions.append((meter.input_end, [0xa5] * (base - meter.input_end), 1))
    if seed:
        regions.append((base, seed, meter.output_size))
    for address, xs, width in regions:
        raw = bytes(xs) if width == 1 else struct.pack(f"<{len(xs)}I", *xs)
        image = "".join(f"\\{x:02x}" for x in raw)
        wat += f'(data (i32.const {address}) "{image}")'
    binary = subprocess.check_output(["wat2wasm", "-", "--output=-"], input=(wat + ")").encode(), timeout=10)
    flags = [flag for x in params for flag in ("-a", f"i32:{x}")]
    trace = subprocess.check_output(["wasm-interp", "-", "--trace", "--host-print", "-r", meter.entry, *flags],
                                    input=binary, timeout=20).decode()
    reply = trace.rstrip().rsplit(" => ", 1)[-1]
    assert reply.startswith("i32:"), reply  # WABT can exit zero on a Wasm trap.
    logs = re.findall(r"called host host.print\(i32:(\d+), i32:(\d+)\)", trace)
    sent = None
    attempts, queries = [], []
    pos = 0
    while pos < len(logs):
        port, answer = map(int, logs[pos])
        if meter.lookup and port == len(replies):
            value, present = map(int, logs[pos+1])
            assert not attempts and present in (0, 1)
            queries.append((answer, value if present else None))
            pos += 2
            continue
        offset, n = map(int, logs[pos+1])
        assert offset == meter.scratch and answer == replies[port]
        data = logs[pos+2:pos+2+n]
        assert len(data) == n and all(int(i) == j for j, (i, _) in enumerate(data))
        payload = [int(x) for _, x in data]
        assert sent is None or sent == payload
        sent = payload
        attempts.append((meter.ports[port], bool(answer)))
        pos += n + 2
    # A private call suspends the wrapper and enters WABT frame #1.
    # Split only on private calls. A reporting host is never a guest frame.
    frames, handoff = [(trace, params)], []
    if meter.chain:
        imports = len(replies) + int(bool(meter.lookup))
        private = "|".join(str(imports + i) for i in range(1, len(meter.functions)))
        parts = re.split(rf"^#0\..*?\| call \$({private})$", trace, flags=re.M)
        for index, body in zip(parts[1::2], parts[2::2], strict=True):
            assert int(index) == len(frames) + imports
            assert len(frames) < len(meter.functions)
            probe = body.partition("| i64.const ")[0]
            args = re.findall(r"^#1\..*?\| i32\.eqz (\d+)$", probe, re.M)
            frames.append((body, list(map(int, args))))
            if len(frames) < len(meter.functions):
                # The wrapper consumes the returned length first, then
                # tests the flag. Both instructions print their operands.
                saved = re.findall(r"^#0\..*?\| local\.set \$\d+, (\d+)$", body, re.M)
                flags = re.findall(r"^#0\..*?\| i32\.eqz (\d+)$", body, re.M)
                # A lookup subsequently updates the cursor and the grant.
                if not meter.lookup or len(frames) != 2:
                    assert len(saved) == len(flags) == 1
                handoff.extend([int(flags[0]), int(saved[0])])
        if meter.lookup and handoff and handoff[0]:
            # Exclude the three instructions checking the producer's pair
            # and the argument loads and call if the consumer was reached.
            visits = len(re.findall(r"^#0\..*?\| i64\.const ", frames[1][0], re.M)) - 3
            cost = 18 + 31 * len(queries)
            if len(frames) > 2:
                visits -= meter.functions[2].arity + 1
            else:
                cost = {1: 12, 2: cost + 5, 5: cost - 8}[int(reply[4:])]
            assert visits == cost, (visits, cost)

    ops = stack = control = 0
    reads, writes, tees, slots, ends = [], [], [], [], []

    def accesses(body, tag):
        load = r"load(?:8_u)?" if meter.byte_input else "load8_u" if meter.packed else "load"
        store = "store8" if meter.packed else "store"
        reads.extend(re.findall(tag + rf".*?\| i32\.{load} \$0:(\d+)\+\$(\d+)$", body, re.M))
        writes.extend(re.findall(tag + rf".*?\| i32\.{store} \$0:(\d+)\+\$(\d+), (\d+)$", body, re.M))

    for i, (body, args) in enumerate(frames):
        fn = meter.functions[i]
        assert len(args) == fn.arity
        # WABT reports a shared value stack, including the suspended
        # caller's slots. Only the lookup wrapper has memory accesses.
        base = meter.functions[0].locals if i else 0
        tag = rf"^#{int(i > 0)}\."
        visits = re.findall(tag + r"\s+\d+: V:(\d+)\s*\| i64\.const (\d+)$", body, re.M)
        assert int(visits[0][0]) == base + fn.locals
        ops += len(visits)
        stack = max(stack, max(int(h) for h, _ in visits) - base - fn.locals)
        control = max(control, max(int(marker) for _, marker in visits))
        if i or not meter.lookup:
            accesses(body, tag)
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
        if i == 1 and meter.lookup:
            accesses(trace, r"^#0\.")  # between first and second helpers
    result = Result(int(reply[4:]), sent, ops, stack, control, len(reads), len(writes))
    mask = (1 << (8*meter.output_size)) - 1
    return Observation(result, [int(a) + int(b) for a, b in reads],
                       [(int(a) + int(b), int(v) & mask) for a, b, v in writes],
                       tees, slots, handoff, ends, attempts, queries)
