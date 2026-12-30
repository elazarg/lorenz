"""Hand-count the typed lookup handoff on a WABT fixture, independently of Lorenz."""
import shutil

from plugin_meter import MASK, Result
from plugin_meter_test import reject
from plugin_ports_meter import imports, meter, offers


def fixture(ports=("publish",), limit=2):
    # The producer always writes two rows but may retain a shorter prefix.
    # The consumer copies the two filled slots and rejects 777 in the first.
    query = len(ports)
    return f"""(module
      {imports(ports)}
      (import "lorenz" "limits" (func (param i32) (result i32 i32)))
      (memory (export "memory") 1 1)
      (global (export "scratch") i32 (i32.const 32))
      (func (export "run") (param i32 i32 i32 i32 i32 i32 i32) (result i32) (local i32)
        local.get 0 i32.const 4 i32.gt_u if i32.const 0 return end
        local.get 1 i32.const 3 i32.lt_u if i32.const 0 return end
        local.get 2 i32.const 8 i32.lt_u if i32.const 0 return end
        local.get 3 i32.eqz if i32.const 0 return end
        local.get 0 local.get 1 local.get 2 local.get 3 local.get 4 local.get 5 local.get 6
        call {query+2} local.set 7 i32.eqz if i32.const 1 return end
        local.get 7 i32.const 2 i32.rem_u
        local.get 7 i32.const 2 i32.div_u i32.const {limit} i32.gt_u i32.or
        if i32.const 1 return end
        i32.const 0 local.set 0 block loop
          local.get 0 local.get 7 i32.eq br_if 1
          local.get 4 i32.eqz if i32.const 2 return end
          local.get 4 i32.const 1 i32.sub local.set 4
          local.get 0 i32.const 1 i32.add i32.const 2 i32.shl
          local.get 0 i32.const 0 i32.add i32.const 2 i32.shl i32.load offset=16
          call {query} i32.eqz if i32.const 5 return end
          i32.store offset=16
          local.get 0 i32.const 2 i32.add local.set 0 br 0
        end end
        local.get 7 local.get 1 local.get 2 local.get 3 local.get 4 call {query+3})
      (func (param i32 i32 i32 i32 i32 i32 i32) (result i32 i32)
        i32.const 0 i32.const 0 i32.load i32.store offset=16
        i32.const 4 i32.const 7 i32.store offset=16
        i32.const 8 i32.const 4 i32.load i32.store offset=16
        i32.const 12 i32.const 7 i32.store offset=16
        local.get 6 local.get 5)
      (func (param i32 i32 i32 i32 i32) (result i32) (local i32)
        local.get 0 if
          i32.const 0 i32.const 4 i32.load offset=16 local.tee 5 i32.store offset=32
          local.get 5 i32.const 777 i32.eq if i32.const 1 return end
          local.get 0 i32.const 2 i32.gt_u if
            i32.const 4 i32.const 12 i32.load offset=16 i32.store offset=32
          end
        end
        local.get 0 i32.const 1 i32.shr_u local.set 5
        {offers(ports, 32, 5)}))"""


KEYS = [MASK, 0]
BOTH = [(MASK, 0), (0, MASK)]


def args(calls=3, size=4, flag=1):
    return [2, 3, 8, 1, calls, size, flag]


def handoff():
    mod = meter(fixture())
    assert mod.lookup == dict(name="limits", stride=2, key=0, slot=1, limit=2)
    assert mod.ports == ["publish"] and mod.cuts == (1, 1)

    # 15 entry checks, 8 dispatch, 16 producer, 3 validity. The loop
    # adds 18 + 31 per completed row, then 5 to exhaust the grant,
    # 23 on a miss or 19 on an abort. Malformed records exit in 12.
    for request, replies, expected, trace in [
        ([MASK]*7, {}, Result(0, None, 6, 2, 1, 0, 0), []),
        (args(flag=0), {}, Result(1, None, 44, 7, 1, 2, 4), []),
        (args(size=3), {}, Result(1, None, 54, 7, 1, 2, 4), []),
        (args(0), {}, Result(2, None, 65, 7, 3, 2, 4), []),
        (args(1), dict(BOTH), Result(2, None, 96, 7, 3, 3, 5), BOTH[:1]),
        (args(1), {}, Result(5, None, 83, 7, 3, 3, 4), [(MASK, None)]),
        (args(2), {MASK: 0}, Result(5, None, 114, 7, 3, 4, 5), [(MASK, 0), (0, None)]),
        (args(), {MASK: "abort"}, Result(None, None, 79, 7, 3, 3, 4), [(MASK, "abort")]),
        (args(), {MASK: 777, 0: 0}, Result(1, None, 141, 7, 3, 5, 7), [(MASK, 777), (0, 0)]),
        (args(2), dict(BOTH), Result(2, None, 156, 7, 3, 6, 8), BOTH),
        (args(size=0), {}, Result(4, [], 81, 7, 2, 2, 4), []),
        (args(size=2), dict(BOTH), Result(4, [0], 125, 7, 3, 4, 6), BOTH[:1]),
        (args(), dict(BOTH), Result(4, [0, MASK], 160, 7, 3, 6, 8), BOTH),
    ]:
        queries, attempts, reads, writes = [], [], [], []
        got = mod.run(KEYS, request, lookup=replies, queries=queries, attempts=attempts,
                      reads=reads, writes=writes, limit=expected.ops)
        assert got == expected and queries == trace, (request, got, queries)
        assert attempts == ([("publish", True)] if got.sent is not None else [])
        # The lookup reads only the retained keys. The consumer sees
        # the filled slots. A failed attempt never stores a value.
        keys = [(1, 0), (1, 8)][:len(trace)]
        assert reads == [(0, 0), (0, 4), *keys, (1, 4), (1, 12)][:got.loads]
        filled = [20, 28][:sum(type(v) is int for _, v in trace)]
        assert writes == [16, 20, 24, 28, *filled, 32, 36][:got.stores]


def route():
    named = meter(fixture(("primary", "backup")))
    # Dispatch and consumer add 6 + 23. The first publication adds
    # 9 operations. A fallback adds another 8, or 4 to stop for credit.
    for calls, reply, status, ops, expected in [
        (3, False, 2, 164, [False]),
        (4, [False, True], 4, 168, [False, True]),
        (MASK, False, 3, 168, [False, False]),
        (4, [False, "abort"], None, 165, [False, "abort"]),
    ]:
        queries, attempts = [], []
        actual = named.run(KEYS, args(calls), reply, lookup=dict(BOTH), queries=queries,
                           attempts=attempts)
        assert actual == Result(status, [0, MASK], ops, 7, 3, 6, 8)
        assert queries == BOTH and attempts == list(zip(named.ports, expected))
        assert len(queries) + len(attempts) <= calls

    # Aliasing key with slot is legal. Duplicate keys still cost one call per row.
    source = fixture().replace("i32.const 0 i32.add", "i32.const 1 i32.add")
    seen = []
    assert meter(source).run(KEYS, args(), lookup={7: 42}, queries=seen).sent == [42, 42]
    assert seen == [(7, 42)]*2

    def snapshot(key):
        if key == 0:
            raise RuntimeError("unavailable")
        return 0

    seen = []
    got = named.run(KEYS, args(), lookup=snapshot, queries=seen)
    assert got == Result(None, None, 110, 7, 3, 4, 5)
    assert seen == [(MASK, 0), (0, "abort")]


def bounds():
    mod = meter(fixture(limit=0))
    assert mod.run(KEYS, args()).status == 1
    assert mod.run(KEYS, args(size=0)).status == 4
    mod = meter(fixture())
    reject(lambda: mod.run(KEYS, args(size=6)), "intermediate length")
    for bad in (False, -1, MASK+1):
        reject(lambda: mod.run(KEYS, args(), lookup={MASK: bad}), "unsigned lookup")
    for old, new in [
            ("i32.const 2 i32.rem_u", "i32.const 1 i32.rem_u"),
            ("i32.const 1 i32.sub", "i32.const 0 i32.sub"),
            ("i32.const 0 i32.add", "i32.const 2 i32.add"),
            ("i32.const 1 i32.add", "i32.const 2 i32.add"),
            ("i32.load offset=16", "i32.load offset=32"),
            ("i32.store offset=16", "i32.store offset=32")]:
        wat = fixture().replace(old, new, 1)
        reject(lambda: meter(wat), "lookup")
    reject(lambda: meter(fixture(("limits",))), "publishing plugin")


if __name__ == "__main__":
    if not all(shutil.which(tool) for tool in ("wat2wasm", "wasm2wat")):
        print("Skipping the lookup meter tests because WABT is unavailable")
        raise SystemExit
    handoff()
    route()
    bounds()
    print("Checked record lookup, shared credits, ordered replies and publication")
