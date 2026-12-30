"""Check byte addressing, unsigned loads and pending updates independently of the compiler."""
import subprocess

from plugin_chain import FIXTURE
from plugin_meter import MASK, Module, Result
from plugin_meter_test import COPY, GATE, assemble, reject


PAIR = """
  local.get 0 local.set 6
  local.get 6 local.get 5 i32.lt_u if (result i32)
    local.get 5 else local.get 6 end local.set 6
  local.get 6 i32.const 3 i32.gt_u
  local.get 0 i32.const 3 i32.gt_u i32.or
  local.get 5 i32.const 2 i32.gt_u i32.or
  if i32.const 0 return end
  i32.const 0 i32.const 1 i32.load8_u offset=3 i32.const 1 i32.shr_u i32.store8 offset=5
  i32.const 1 i32.const 0 i32.load8_u i32.store8 offset=5
  i32.const 5 i32.const 2 call $publish i32.const 3 i32.add
"""

# Commit the first byte. The second stays pending until publication.
UPDATE = "(local i32 i32 i32 i32) " + GATE + """
  i32.const 0 i32.const 511 i32.store8 offset=4
  i32.const 1 local.set 6 local.get 6 local.set 7
  i32.const 1 i32.const 128 i32.store8 offset=4
  i32.const 2 local.set 6
  local.get 5 local.tee 8 local.get 7 i32.ge_u
  local.get 8 local.get 6 i32.lt_u i32.and if
    local.get 8 i32.const 1073741823 i32.and i32.load8_u offset=4 local.set 9
    local.get 8 i32.const 1073741823 i32.and
    local.get 9 i32.const 129 i32.add i32.store8 offset=4
    i32.const 1 local.set 10
  else i32.const 0 local.set 10 end
  i32.const 4 local.get 6 call $publish i32.const 3 i32.add
"""


def copy():
    body = (COPY.replace("i32.const 2 i32.shl", "i32.const 1073741823 i32.and")
            .replace("i32.load", "i32.load8_u").replace("i32.store offset=16", "i32.store8 offset=4")
            .replace("i32.const 16", "i32.const 4"))
    packed = Module(assemble(body, "runBytes"))
    words = Module(assemble(COPY))
    args = [4, 10, 0, 0, 1, 259]
    data = bytes([0, 127, 128, 255])
    a, b = packed.run(data, args), words.run(data, args)
    assert a == Result(4, [3, 130, 131, 2], b.ops, b.stack, b.control, 4, 4)
    assert b.sent == [259, 386, 387, 514]
    reject(lambda: packed.run([256]*4, args), "expected a byte")
    assert packed.run([], [MASK, *args[1:]]) == Result(0, None, 6, 2, 1, 0, 0)
    reject(lambda: Module(assemble(body)), "access width")
    reject(lambda: Module(assemble(COPY, "runBytes")), "access width")
    reject(lambda: Module(assemble(body.replace("load8_u", "load8_s"), "runBytes")), "unsupported")
    for name in ("runBytes0", "runBytes1", "runBytes02"):
        reject(lambda: Module(assemble(body, name)), "publishing plugin")
    chain = FIXTURE.replace('"run"', '"runBytes"')
    raw = subprocess.check_output(["wat2wasm", "-", "--output=-"], input=chain.encode())
    reject(lambda: Module(raw), "single pass")


def readers():
    pair = Module(assemble(PAIR, "runBytes2"))
    assert (pair.packed, pair.caps, pair.offsets, pair.scratch) == (True, [3, 2], [0, 3], 5)
    data, args = [[200, 1, 2], [3, 255]], [3, 0, 0, 0, 1, 2]
    reads, writes = [], []
    got = pair.run(data, args, reads=reads, writes=writes)
    # Right-shifting 255 distinguishes an unsigned byte load from sign extension.
    assert got == Result(4, [127, 200], 36, 3, 1, 2, 2)
    assert reads == [(1, 1), (0, 0)] and writes == [5, 6]
    assert pair.run([[], []], [*args[:-1], 3]) == Result(0, None, 22, 3, 1, 0, 0)
    reject(lambda: pair.run(data, [*args[:-1], 1]), "outside initialized")
    for old, new, reason in [
            ("0 i32.load8_u", "3 i32.load8_u", "outside initialized"),
            ("offset=3", "offset=5", "outside input"),
            ("offset=5", "offset=4", "outside scratch"),
            ("5 i32.const 2 call", "5 i32.const 3 call", "publication")]:
        assert old in PAIR
        bad = Module(assemble(PAIR.replace(old, new, 1), "runBytes2"))
        reject(lambda: bad.run(data, args), reason)


def pending():
    update = Module(assemble(UPDATE, "runBytes"))
    for i in (0, 1, 2, (1 << 30) + 1, MASK):
        reads, writes = [], []
        r = update.run([], [0, 0, 0, 0, 1, i], reads=reads, writes=writes, pending=True)
        assert r.sent == [255, 1 if i == 1 else 128]
        assert reads == [(-1, 5)]*(i == 1) and writes == [4, 5] + [5]*(i == 1)
    for old, new, reason in [
            ("1073741823", "1", "malformed pending update"),
            ("2 local.set 6", "3 local.set 6", "pending scratch prefix"),
            ("local.get 9", "i32.const 1 i32.sub local.get 9", "changed address")]:
        assert old in UPDATE
        bad = Module(assemble(UPDATE.replace(old, new, 1), "runBytes"))
        reject(lambda: bad.run([], [0, 0, 0, 0, 1, 1], pending=True), reason)


if __name__ == "__main__":
    copy()
    readers()
    pending()
    print("Checked packed plugin memory, byte widths and guarded updates")
