"""Hand-counted WebAssembly control and memory fixtures. Requires WABT."""
import struct
import subprocess

from plugin_meter import MASK, Module, Result


def assemble(body):
    source = f"""(module
      (import "lorenz" "publish" (func $publish (param i32 i32) (result i32)))
      (memory (export "memory") 1 1)
      (func (export "run") (param i32 i32 i32 i32 i32 i32) (result i32)
        (local i32) {body} return))"""
    return subprocess.check_output(["wat2wasm", "-", "--output=-"], input=source.encode())


COPY = """
  local.get 0 i32.const 4 i32.gt_u if i32.const 0 return end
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
BYTES = """
  i32.const 16 i32.const 0 i32.load offset=1 align=1 i32.store
  i32.const 16 i32.const 1 call $publish
  i32.const 3 i32.add
"""


def check():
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
    assert read.run([0x33221100, 0x77665544], args) == Result(4, [0x44332211], 10, 2, 0, 1, 1)
    # Memory immediates use an unbounded effective address. Eager select
    # evaluates both values, including a trapping division.
    for body, error in [("i32.const -1 i32.load offset=1", struct.error),
                        ("i32.const 1 i32.const 2 i32.const 0 i32.div_u i32.const 1 select",
                         ZeroDivisionError)]:
        try:
            Module(assemble(body)).run([], args)
        except error:
            continue
        raise AssertionError("expected a trap")


if __name__ == "__main__":
    check()
    print("Checked plugin meter against hand-counted WebAssembly")
