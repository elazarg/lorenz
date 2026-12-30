"""Check indexed reads against the source, a reused Node instance and WABT."""
import json
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

from plugin_meter import MASK
from plugin_readers import compile_checked, request_ops, wire
from plugins import EX, NODE, engine, expect, invoke

GATHER = EX / "gather.lor"
FOLLOW = """stream follow(mut array dst, array requests, array table) returns word steps infer {
  emit dst 7;
  finish dst 1;
  for k in requests {
    emit dst k;
    if index j = k + 1 in table {
      if index x = j in table { emit dst x; finish dst 1; break; }
      else { finish dst 0; break; }
    } else { finish dst 0; }
  }
  emit dst 42;
  return 1;
}
plugin follow upto 32 publish with quota(Calls);
"""


def gather():
    for table, indexes in [
            ([8, 0, MASK], [2, 0, 1, 2]),
            ([9], [1]),  # The previous call left a word here.
            ([], [0]), ([], []), ([4], []),
            ([5, 6], [1, 2, 0]), ([9], [1 << 30]), ([9], [1 << 31, MASK]),
            (list(range(4096)), [4095, 0]), ([1]*4096, [4096])]:
        steps, cells = 6*len(indexes) + 11, len(table) + 2*len(indexes)
        price = invoke("price", GATHER, len(table), len(indexes))
        expect(f"steps<={steps} cells<={cells} frames<=1", price)
        reads, values = [], []
        for i, k in enumerate(indexes):
            reads.append((1, i))
            if k < len(table):
                reads.append((0, k))
                values.append(table[k])
        ok = len(values) == len(indexes)
        status, sent = (4, values) if ok else (1, None)
        yield [table, indexes], [steps, cells, 1, 1], status, sent, reads, len(values)
    for args in ([16, 3, 1, 1], [17, 2, 1, 1], [17, 3, 0, 1]):
        yield [[8], [0]], args, 0, None, [], 0
    yield [[8], [0]], [17, 3, 1, 0], 2, None, [(1, 0), (0, 0)], 1
    yield [[8], [0]], [17, 3, 1, 2], 3, [8], [(1, 0), (0, 0)], 1


def follow():
    # The first miss rolls back to the checkpoint. MASK+1 wraps to zero.
    # Each inner arm must leave the enclosing loop before its next load.
    table, args = [2, 10, 20], [MASK, MASK, 1, 1]
    yield [[3, MASK, 0], table], args, 4, [7, MASK, 20, 42], [(0, 0), (0, 1), (1, 0), (1, 2)], 5
    yield [[0, MASK], table], args, 4, [7, 42], [(0, 0), (1, 1)], 3
    for inputs in ([[8]*33, table], [[0], [8]*33]):
        yield inputs, args, 0, None, [], 0


def check(source, wasm, limit, cases):
    meter, bill = compile_checked(source, wasm, 2, limit=limit)
    rows, replies = [], []
    for inputs, args, status, sent, words, stores in cases:
        ack = status != 3
        spent = int(sent is not None)
        text = invoke("trace", source, *wire(inputs), *args, *([] if ack else ["--refuse"]))
        value = "none" if sent is None else json.dumps(sent, separators=(",", ":"))
        expect(f"status={status} sent={value} spent={spent} remaining={args[3]-spent}", text)
        rows.append((inputs, args, ack))
        replies.append(dict(status=status, sent=sent, spent=spent, remaining=args[3]-spent))
        if meter:
            reads = []
            raw = [len(inputs[0]), *args, len(inputs[1])]
            bound = request_ops(source, wasm, list(map(len, inputs))) if all(len(a) <= limit for a in inputs) else bill["ops"]
            r = meter.run(inputs, raw, ack, limit=bound, reads=reads)
            assert (r.status, r.sent, r.loads, r.stores) == (status, sent, len(words), stores)
            assert reads == [(reader, 4*i) for reader, i in words]
            assert r.stack <= bill["stack"] and r.control <= bill["control"]
            expect(f"ops={r.ops} stack={r.stack} control={r.control}", text)
    if NODE:
        assert engine(wasm, rows) == replies
    print(f"Checked {len(rows)} requests for {source.name}")


def corrupt(source, wasm, changes):
    binary = wasm.read_bytes()
    bad = wasm.with_suffix(".bad.wasm")
    for old, new in changes:
        assert old in binary
        bad.write_bytes(binary.replace(old, new, 1))
        if shutil.which("wasm-validate"):
            subprocess.run(["wasm-validate", bad], check=True)
        invoke("certify", source, bad, reject=True)


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        wasm = Path(folder) / "gather.wasm"
        check(GATHER, wasm, 4096, gather())
        # The selector is a local.get immediately followed by local.tee.
        guard = b"\x20\x00\x49\x04\x40"
        selector = wasm.read_bytes().split(guard, 1)[0][-4:]
        assert selector[::2] == b"\x20\x22"
        corrupt(GATHER, wasm, [
            (selector, b"\x20\x05" + selector[2:]),  # selector replaced by an input length
            (selector, selector[:3] + b"\x00"),  # overwrite a parameter
            (guard, b"\x20\x05\x49\x04\x40"),  # wrong reader length
            (guard, b"\x20\x00\x4d\x04\x40"),  # inclusive comparison
            (b"\x28\x02\x00", b"\x28\x02\x04")])  # shifted table
        source = Path(folder) / "follow.lor"
        source.write_text(FOLLOW)
        wasm = source.with_suffix(".wasm")
        check(source, wasm, 32, follow())
        corrupt(source, wasm, [(b"\x0c\x03", b"\x0c\x02")])  # wrong break depth
