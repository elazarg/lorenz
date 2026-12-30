"""Check source and guest scan prices across snapshots, branches and handoffs."""
from pathlib import Path
from tempfile import TemporaryDirectory

from plugin_meter import MASK
from plugin_readers import compile_checked, request_ops, wire
from plugin_repeat import check
from plugins import EX, expect, invoke, report


REVERSE = """stream recent(mut array dst, array history, word count) returns word steps infer {
  let i = len(history);
  repeat min(count, len(history)) {
    set i = i - 1;
    if index x = i in history { emit dst x; }
  }
  return 1;
}
plugin recent upto 4096 publish with quota(Calls);
"""

CHANGE = """stream snapshot(mut array dst, array history, word count) returns word steps infer {
  let k = min(count, len(history));
  repeat min(k,7) {
    set k = count;
    if count == 1 { break; }
    emit dst k;
  }
  return 1;
}
plugin snapshot upto 16 publish with quota(Calls);
"""


def descending(words, count):
    return words[::-1][:count]


def samples():
    for n in (0, 1, 6, 7, 8, 10):
        for requested in (0, 1, 3, MASK):
            yield list(range(n)), [requested]


def prices(tmp):
    src = tmp / "recent.lor"
    src.write_text(REVERSE)
    bill = check(tmp, src, 4096, lambda n: (11*n + 15, 2*n), descending, samples())
    expect("steps<=45071 cells<=8192", invoke("price", src, 4096))
    # A maximal count reaches both the request and deployment ceilings.
    wasm = src.with_suffix(".wasm")
    # The surface form and explicit cursor have the same certified code.
    assert invoke("certify", EX / "recent.lor", wasm) == invoke("certify", src, wasm)
    assert bill["ops"] == request_ops(src, wasm, [4096]) == 64 + 32*4096
    req = ("certify", src, wasm, "--lengths", 10)
    invoke(*req, "--ops", bill["ops"], "--request-ops", 384)
    expect("exceeds target limits", invoke(*req, "--ops", bill["ops"]-1, reject=True))
    expect("--request-ops allows", invoke(*req, "--request-ops", 383, reject=True))
    trace = invoke("trace", src, "--wasm", wasm, "0,1,2,3,4,5,6,7,8,9", 125, 20, 1, 1, MASK)
    assert report(trace)["ops"] == request_ops(src, wasm, [10]) == 384

    # Multiply both capped terms by their rates before adding them.
    # This exact linear ceiling needs min(n,k) <= n even for a huge k.
    linear = REVERSE.replace("steps infer", "budget steps 11*n + 11 width n")
    src.write_text(linear)
    expect("steps<=11*n + 15", invoke("check", src))
    src.write_text(linear.replace("+ 11", "+ 10"))
    expect("pass step estimate", invoke("check", src, reject=True))

    # If the static limit wins, no final zero probe is executed.
    capped = REVERSE.replace("min(count, len(history))", "min(min(count,len(history)),7)")
    src = tmp / "capped.lor"
    src.write_text(capped)
    check(tmp, src, 4096, lambda n: (9*min(n, 7) + 2*min(n+1, 7) + 15, n+min(n, 7)),
          lambda xs, count: descending(xs, min(count, 7)), samples())
    pinned = capped.replace("steps infer", "budget steps 88 width 7")
    src.write_text(pinned)
    expect("steps<=92 cells<=7", invoke("price", src, 0))
    src.write_text(pinned.replace("steps 88", "steps 87"))
    expect("pass step estimate", invoke("check", src, reject=True))


def reader_slots(tmp):
    # Lengths after the first reader occupy slots 5 and 6, after all four
    # grants. Neither an unrelated long reader nor an empty one sets the cap.
    for extra, prefix in enumerate(("array a, ", "array a, array b, "), 1):
        src = tmp / f"readers{extra+1}.lor"
        src.write_text(REVERSE.replace("array history", prefix + "array history"))
        wasm = src.with_suffix(".wasm")
        _, bill = compile_checked(src, wasm, extra+1, limit=4096)
        fixed = request_ops(src, wasm, [4096]*extra + [0])
        assert bill["ops"] == fixed + 32*4096
        assert request_ops(src, wasm, [4096]*extra + [10]) == fixed + 320
        assert request_ops(src, wasm, [0]*extra + [10]) == fixed + 320
        inputs = wire([[]]*extra + [list(range(10))])
        trace = invoke("trace", src, "--wasm", wasm, *inputs, 125, 20, 1, 1, MASK)
        expect("status=4 sent=[9,8,7,6,5,4,3,2,1,0]", trace)
        assert report(trace)["ops"] == fixed + 320


def changes(tmp):
    src = tmp / "change.lor"
    src.write_text(CHANGE)
    check(tmp, src, 16, lambda n: (6*min(n, 7) + 2*min(n+1, 7) + 15, n+min(n, 7)),
          lambda xs, k: [] if k == 1 else [k]*min(k, len(xs), 7), samples())
    # Writing k inside the loop leaves the private countdown snapshot intact.
    wasm = src.with_suffix(".wasm")
    fixed = request_ops(src, wasm, [0])
    for n in (3, 16):
        assert request_ops(src, wasm, [n]) == fixed + 24*min(n, 7)
    # A write before the snapshot, even on just one path, invalidates
    # the length bound. Seven visits are possible on an empty reader.
    reassigned = CHANGE.replace("  repeat", "  if count { set k = count; }\n  repeat")
    overwritten = reassigned.replace("if count { set k = count; }", "set k = count;")
    for name, code, steps in (("overwritten", overwritten, 73), ("reassigned", reassigned, 75)):
        src = tmp / f"{name}.lor"
        src.write_text(code)
        bill = check(tmp, src, 16, lambda n: (steps, n+7),
                     lambda xs, k: [] if k == 1 else [k]*min(k, 7), [([], [MASK]), ([2], [3])])
        wasm = src.with_suffix(".wasm")
        trace = invoke("trace", src, "--wasm", wasm, "-", steps, 7, 1, 1, MASK)
        assert report(trace)["ops"] == request_ops(src, wasm, [0]) == bill["ops"]
    src = tmp / "reassigned.lor"
    src.write_text(reassigned.replace("steps infer", "steps at_most 8*n + 20"))
    expect("pass step estimate", invoke("check", src, reject=True))
    src.write_text(reassigned.replace("if count { set k = count; }", "if count { set k = 0; }"))
    expect("steps<=21 cells<=0", invoke("price", src, 0))


def handoff(tmp):
    src, wasm = EX / "cascade.lor", tmp / "cascade.wasm"
    args = ("--lengths", 10, "--words", "10,10,10,2,10,4", "--request-ops", 10692)
    text = invoke("compile", src, wasm, *args)
    assert text == invoke("certify", src, wasm, *args)
    expect("intermediate<=10,10,10,10,4 guest_ops<=10692", text)
    # Tightening only the first handoff changes the later countdowns.
    small = invoke("certify", src, wasm, "--lengths", 10, "--words", "3,10,10,2,10,4")
    expect("intermediate<=3,3,3,3,3 guest_ops<=4678", small)
    expect("--request-ops allows",
           invoke("certify", src, wasm, "--lengths", 10, "--request-ops", 10692, reject=True))


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        prices(Path(folder))
        reader_slots(Path(folder))
        changes(Path(folder))
        handoff(Path(folder))
