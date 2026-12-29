"""Hand-counted WebAssembly control and memory fixtures. Requires WABT."""
import struct
import subprocess

from plugin_meter import MASK, Module, Result


def assemble(body, export="run"):
    source = f"""(module
      (import "lorenz" "publish" (func $publish (param i32 i32) (result i32)))
      (memory (export "memory") 1 1)
      (func (export "{export}") (param i32 i32 i32 i32 i32 i32) (result i32)
        (local i32) {body} return))"""
    return subprocess.check_output(["wat2wasm", "-", "--output=-"], input=source.encode())


GATE = "local.get 0 i32.const 4 i32.gt_u if i32.const 0 return end\n"
COPY = GATE + """
  local.get 1 i32.const 10 i32.lt_u if i32.const 0 return end
  block loop
    local.get 6 local.get 0 i32.ge_u br_if 1
    local.get 6 i32.const 2 i32.shl
    local.get 6 i32.const 2 i32.shl i32.load local.get 5 i32.add
    i32.store offset=16
    local.get 6 i32.const 1 i32.add local.tee 6 local.get 0 i32.lt_u br_if 0
  end end
  local.get 5 i32.eqz if i32.const 1 return end
  local.get 4 i32.eqz if i32.const 2 return end
  i32.const 16 local.get 0 call $publish
  if (result i32) i32.const 4 else i32.const 3 end
"""
BREAK = """
  block loop
    local.get 0 i32.eqz br_if 1
    local.get 0 i32.const 1 i32.sub local.set 0 br 0
  end end i32.const 4
"""
JOIN = """
  i32.const 100 block (result i32)
    i32.const 7 i32.const 11 local.get 0 br_if 0 i32.add
  end i32.add
"""
BYTES = GATE + """
  i32.const 16 i32.const 0 i32.load offset=1 align=1 i32.store
  i32.const 16 i32.const 1 call $publish
  i32.const 3 i32.add
"""


PAIR = """
  local.get 0 local.set 6
  local.get 6 local.get 5 i32.lt_u if (result i32)
    local.get 5 else local.get 6 end local.set 6
  local.get 6 i32.const 4 i32.gt_u if i32.const 0 return end
  i32.const 0 i32.const 0 i32.load offset=16 i32.store offset=32
  i32.const 4 i32.const 0 i32.load i32.store offset=32
  i32.const 32 i32.const 2 call $publish i32.const 3 i32.add
"""


def reject(run, message):
    try:
        run()
    except ValueError as error:
        assert message in str(error), error
        return
    raise AssertionError(f"expected {message}")


def readers():
    pair = Module(assemble(PAIR, "run2"))
    assert (pair.readers, pair.input_limit, pair.scratch) == (2, 4, 32)
    xs = [[11, 12], [21, 22]]
    args = [2, 0, 0, 0, 1, 2]
    # Eight operations for the maximum, four for admission, eight for
    # copying the first word of each reader and six for publication.
    for a, b in ((1, 2), (2, 1), (2, 2)):
        assert pair.run(xs, [a, 0, 0, 0, 1, b]) == Result(4, [21, 11], 26, 2, 1, 2, 2)
    for a, b in ((MASK, 1), (1, 5)):
        assert pair.run([[], []], [a, 0, 0, 0, 1, b]) == Result(0, None, 14, 2, 1, 0, 0)
    reject(lambda: pair.run(xs[:1], args), "number of input arrays")
    reject(lambda: pair.run(xs, args[:5]), "arguments")
    reject(lambda: pair.run([[11], [21]], args), "uninitialized")
    reject(lambda: Module(assemble(PAIR, "run3")), "too few parameters")
    for name in ("run1", "run02", "run0"):
        reject(lambda: Module(assemble(PAIR, name)), "publishing plugin")
    reject(lambda: Module(assemble(PAIR.replace("local.get 5", "local.get 0"), "run2")),
           "reader maximum")

    # Data from an earlier call and values past a declared length cannot
    # make a gap readable, even when the following reader is initialized.
    reject(lambda: pair.run(xs, [2, 0, 0, 0, 1, 0]), "outside initialized")
    for old, new, why in [
            ("0 i32.load offset=16", "8 i32.load offset=16", "outside initialized"),
            ("0 i32.load i32.store", "16 i32.load i32.store", "outside initialized"),
            ("offset=16", "offset=32", "outside input"),
            ("i32.store offset=32", "i32.store offset=16", "outside scratch"),
            ("i32.store offset=32", "i32.store offset=65536", "outside scratch"),
            ("32 i32.const 2 call", "16 i32.const 2 call", "publication"),
            ("32 i32.const 2 call", "32 i32.const 3 call", "publication")]:
        assert old in PAIR
        bad = Module(assemble(PAIR.replace(old, new, 1), "run2"))
        reject(lambda: bad.run(xs, args), why)


def check():
    readers()
    copy = Module(assemble(COPY))
    assert (copy.arity, copy.locals, copy.pages) == (6, 7, 1)
    assert copy.run([], [MASK, 0, 0, 0, 0, 0]) == Result(0, None, 6, 2, 1, 0, 0)
    assert copy.run([7], [1, 9, 0, 0, 1, 0]) == Result(0, None, 10, 2, 1, 0, 0)
    # A zero increment fails this fixture's final check, even with zero calls.
    # Both later failures can write scratch without publishing anything.
    assert copy.run([7], [1, 10, 0, 0, 0, 0]) == Result(1, None, 36, 3, 2, 1, 1)
    assert copy.run([7], [1, 10, 0, 0, 0, 1]) == Result(2, None, 39, 3, 2, 1, 1)
    for accept in (True, False):
        status = 4 if accept else 3
        for n in range(5):
            got = copy.run([1, MASK, 3, 8], [n, 10, 0, 0, 1, 3], accept)
            # Fourteen guard instructions, two openers, 21 per copied word,
            # and six for publication. The empty path executes one early exit.
            assert got == Result(status, [4, 2, 6, 11][:n], 22 + 21*n if n else 26,
                                 3 if n else 2, 2, n, n)
    args = [0]*6
    loop = Module(assemble(BREAK))
    for n in range(8):
        args[0] = n
        assert loop.run([], args) == Result(4, None, 7 + 8*n, 2 if n else 1, 2, 0, 0)
    join = Module(assemble(JOIN))
    for n in (0, 1):
        args[0] = n
        assert join.run([], args) == Result(111 if n else 118, None, 9-n, 4, 1, 0, 0)
    read = Module(assemble(BYTES))
    args[0] = 2
    assert read.run([0x33221100, 0x77665544], args) == Result(4, [0x44332211], 14, 2, 1, 1, 1)
    args[0] = 1
    reject(lambda: read.run([0x33221100, 0x77665544], args), "outside initialized")
    # Memory immediates use an unbounded effective address. Eager select
    # evaluates both values, including a trapping division.
    for body, error in [("i32.const -1 i32.load offset=1", struct.error),
                        ("i32.const 1 i32.const 2 i32.const 0 i32.div_u i32.const 1 select",
                         ZeroDivisionError)]:
        try:
            Module(assemble(GATE + body)).run([], args)
        except error:
            continue
        raise AssertionError("expected a trap")


if __name__ == "__main__":
    check()
    print("Checked plugin meter against hand-counted WebAssembly")
