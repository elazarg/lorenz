"""Hand-count named publication attempts without invoking the Lorenz compiler or host."""
import shutil
import subprocess

from plugin_chain import FIXTURE
from plugin_meter import MASK, Module, Result
from plugin_meter_test import GATE, reject
from plugin_packed_meter import PAIR

NAMES = ["relay", "_archive2", "queue"]
CALL = '(import "lorenz" "{}" (func (param i32 i32) (result i32)))'


def meter(source):
    return Module(subprocess.check_output(["wat2wasm", "-", "--output=-"], input=source.encode()))


def imports(names):
    return "\n".join(CALL.format(name) for name in names)


def offers(names, base, count):
    body = "local.get 4 i32.eqz if i32.const 2 return end\n"
    for i in range(len(names)):
        if i:
            body += f"local.get 4 i32.const {i+1} i32.lt_u if i32.const 2 return end\n"
        body += f"i32.const {base} local.get {count} call {i} if i32.const 4 return end\n"
    return body + "i32.const 3 return"


def single(names, packed=False):
    base, load, store = (4, "load8_u", "store8") if packed else (16, "load", "store")
    export = "runBytes" if packed else "run"
    return f"""(module {imports(names)}
      (memory (export "memory") 1 1)
      (func (export "{export}") (param i32 i32 i32 i32 i32 i32) (result i32) (local i32)
        {GATE}
        local.get 0 if
          i32.const 0 i32.const 0 i32.{load} i32.const 1 i32.add i32.{store} offset={base}
          i32.const 1 local.set 6
        end
        local.get 5 i32.eqz if i32.const 1 return end
        {offers(names, base, 6)}))"""


def paths():
    for name in ("publish", "dispatch"):
        mod = meter(single([name]))
        log = []
        assert mod.ports == [name]
        assert mod.run([], [0, 0, 0, 0, 1, 1], [False], attempts=log) == Result(
            3, [], 18, 2, 1, 0, 0)
        assert log == [(name, False)]
    # Four length checks, two operations to enter the copy and eight to
    # produce a word. A successful path then pays 3+3 for validity and
    # funding, 4 per offer, 4 per extra credit check, and 2 for the exit.
    for packed in (False, True):
        mod = meter(single(NAMES, packed))
        assert mod.ports == NAMES
        assert mod.run([], [MASK, 0, 0, 0, 3, 1]) == Result(0, None, 6, 2, 1, 0, 0)
        assert mod.run([255], [1, 0, 0, 0, 0, 0]) == Result(1, None, 19, 3, 1, 1, 1)
        for calls, replies, status, ops, tried in [
            (0, True, 2, 22, []),
            (1, True, 4, 26, [True]),
            (1, False, 2, 30, [False]),
            (2, [False, True, True], 4, 34, [False, True]),
            (2, False, 2, 38, [False, False]),
            (3, [False, False, True], 4, 42, [False, False, True]),
            (MASK, False, 3, 42, [False]*3),
        ]:
            for xs in ([255], []):
                attempts = []
                args = [len(xs), 0, 0, 0, calls, 1]
                r = mod.run(xs, args, replies, attempts=attempts, limit=ops)
                data = [0 if packed else 256] if xs else []
                assert attempts == list(zip(NAMES, tried))
                assert r == Result(status, data if tried else None, ops if xs else ops-8,
                                   3 if xs else 2, 1, len(xs), len(xs))
    # The maximum table keeps the same operand and control peaks.
    names = [f"s{i}" for i in range(16)]
    logs = []
    got = meter(single(names)).run([], [0, 0, 0, 0, 16, 1], False, attempts=logs)
    assert got == Result(3, [], 18 + 15*8, 2, 1, 0, 0) and logs == [(k, False) for k in names]


def layouts():
    # The packed two-reader fixture takes 30 operations through the two
    # stores. Add two to save the length and 28 to decline all three offers.
    pair = PAIR.split("i32.const 5 i32.const 2 call")[0]
    raw = f"""(module {imports(NAMES)}
      (memory (export "memory") 1 1)
      (func (export "runBytes2") (param i32 i32 i32 i32 i32 i32) (result i32) (local i32)
        {pair} i32.const 2 local.set 6
        local.get 5 i32.eqz if i32.const 1 return end {offers(NAMES, 5, 6)}))"""
    mod = meter(raw)
    assert mod.run([[200], [1, 255]], [1, 0, 0, 0, 3, 2], False) == Result(
        3, [127, 200], 60, 3, 1, 2, 2)

    # Adding two imports shifts both private helpers from 2,3 to 4,5.
    pipeline = (FIXTURE.split("local.get 4 i32.eqz")[0]
                .replace(CALL.format("publish"), imports(NAMES))
                .replace("call 2", "call 4").replace("call 3", "call 5") + offers(NAMES, 32, 0) + "))")
    mod = meter(pipeline)
    assert mod.chain and mod.ports == NAMES and mod.cuts == (1, 1)
    assert mod.run([0], [1, 3, 4, 1, 3]) == Result(1, None, 36, 5, 1, 1, 2)
    log = []
    assert mod.run([7], [1, 3, 4, 1, 1], False, attempts=log) == Result(2, [7], 57, 5, 1, 2, 3)
    assert log == [("relay", False)]
    assert mod.run([7], [1, 3, 4, 1, 3], [False, False, True]) == Result(4, [7], 69, 5, 1, 2, 3)
    reject(lambda: meter(pipeline.replace("call 1 ", "call 0 ")), "chain call structure")


def malformed():
    reject(lambda: meter(single(["a", "a"])), "publishing plugin")
    reject(lambda: meter(single(["has-dash"])), "unexpected plugin declaration")
    reject(lambda: meter(single([f"s{i}" for i in range(17)])), "publishing plugin")
    wat = single(NAMES)
    mod = meter(wat)
    # Both variants type-check. One exports an import and the other changes
    # the signature of every port by removing the count.
    wrong = wat.replace('(func (export "run")', '(export "run" (func 1)) (func')
    reject(lambda: meter(wrong), "publishing plugin")
    narrow = wat.replace("(param i32 i32)", "(param i32)").replace("local.get 6 call", "call")
    reject(lambda: meter(narrow), "publication signature")
    args = [1, 0, 0, 0, 1, 1]
    for bad in ([True], [True, False, 0], [True]*4):
        reject(lambda: mod.run([1], args, bad), "boolean reply")
    reject(lambda: meter(wat.replace("call 1 ", "call 2 ")), "publication call order")
    again = meter(wat.replace("call 0 if", "call 0 i32.eqz if"))
    reject(lambda: again.run([1], [*args[:4], 3, 1]), "unexpected publication attempt")
    for old, new, why in [
            ("i32.const 2 i32.lt_u", "i32.const 1 i32.lt_u", "unfunded"),
            ("local.get 6 call 1", "local.get 1 call 1", "payload changed"),
            ("i32.const 16 local.get 6 call 1", "i32.const 12 local.get 6 call 1", "payload changed"),
            ("local.get 4 i32.const 2", "i32.const 16 i32.const 1 i32.store local.get 4 i32.const 2",
             "store after publication")]:
        broken = meter(wat.replace(old, new))
        request = args if why == "unfunded" else [*args[:4], 3, 1]
        reject(lambda: broken.run([1], request, False), why)


if __name__ == "__main__":
    if not all(shutil.which(tool) for tool in ("wat2wasm", "wasm2wat")):
        print("Skipping the named publication meter tests because WABT is unavailable")
        raise SystemExit
    paths()
    layouts()
    malformed()
    print("Checked ordered offers, credit exhaustion, retained payloads and private call indices")
