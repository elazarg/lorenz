"""Check positional reader capacities on the same Wasm page, including empty regions."""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from plugin_chain import compare
from plugin_handoff import COPIES
from plugin_meter import MASK, Module
from plugin_meter_test import reject
from plugin_queries import counts, price
from plugin_readers import wire
from plugin_routes import INDEPENDENT
from plugins import EX, NODE, ROOT, WABT, engine, expect, invoke, report
from source import CLI

COMPACT = EX / "ranges-compact.lor"
LIMITS = (16000, 128, 128)
TARGET = ("--pages", 1, "--ops", 999999)


def csv(ns):
    return ",".join(map(str, ns))


def checked(src, wasm, limits, extra=(), *, widths=()):
    args = (*TARGET, *extra)
    text = invoke("compile", src, wasm, *args)
    assert text == invoke("certify", src, wasm, *args)
    expect(f"capacities=({csv(limits)})", text)
    low = 4*sum(limits)
    high = low + 4*max(widths[::2], default=0)
    bases = [low if i % 2 == 0 else high for i in range(len(widths))]
    scratch = bases[-1] if bases else low
    expect(f"scratch_offset={scratch} ", text)
    if bases:
        expect(f"intermediate<={csv(widths[:-1])} ", text)
        expect(f"intermediate_offset={csv(bases[:-1])} guest_frames=2", text)
    bill = report(text)
    assert bill["pages"] == 1 and bill["ops"] < 1000000
    meter = Module(wasm.read_bytes()) if WABT else None
    if meter:
        assert meter.shaped and meter.caps == list(limits)
        assert meter.offsets == [4*sum(limits[:i]) for i in range(len(limits))]
        assert meter.scratch == scratch
        if bases:
            assert meter.buffers[0] == (low, high)
            assert len(meter.cuts) == len(widths)
    return meter, bill


def ranges(wasm, meter, bill):
    # Fill every word of the page, then reuse the same instance with stale
    # timestamps, endpoints and output beyond the current prefixes.
    times = [i//4 for i in range(15998)] + [MASK, MASK]
    lows = [31*i for i in range(126)] + [MASK, 9]
    highs = [x+30 for x in lows[:-2]] + [MASK, 7]
    assert price([times, lows, highs]) == (178960, 16384, None)
    rows, replies = [], []
    for readers in ([times, lows, highs], [[0], [4], [MASK]], [[], [0], [MASK]],
                    [[], [], []], [[2, 2], [1, 2], [3]], [[2, 1], [1], [2]]):
        pairs = min(len(readers[1]), len(readers[2]))
        for r, reads in compare(COMPACT, wasm, (), meter, bill, rows, replies, readers, [],
                                price(readers), counts(*readers), full=readers[0] is times):
            assert r.stores == pairs
            endpoints = [(k, 4*j) for j in range(pairs) for k in (1, 2)]
            assert [(k, i) for k, i in reads if k] == endpoints
    if NODE:
        assert engine(wasm, rows) == replies
    print(f"Checked {len(rows)} compact range requests")


def overflows(tmp, src, wasm, meter, limits, names):
    args = [MASK, MASK, 1, 1]
    for i, name in enumerate(names):
        lengths = [min(1, n) for n in limits]
        lengths[i] = limits[i] + 1
        why = f"reader '{name}' length {lengths[i]} exceeds plugin limit {limits[i]}"
        expect(why, invoke("price", src, *lengths, reject=True))
        expect(why, invoke("target", src, "--lengths", csv(lengths), reject=True))
        expect(why, invoke("certify", src, wasm, "--lengths", csv(lengths),
                           "--quote-json", reject=True))

        inputs = [[0]*n for n in lengths]
        trace = invoke("trace", src, "--wasm", wasm, *wire(inputs), *args)
        expect("denied status=0 sent=none spent=0 remaining=1", trace)
        expect("work=0 cells=0 frames=0", trace)
        assert trace.splitlines()[0] == invoke("run", src, *wire(inputs), *args)
        files = []
        for j, words in enumerate(inputs):
            path = tmp / f"reader{j}"
            path.write_bytes(bytes(words))
            files.extend(["--reader-bytes" if j else "--bytes", path])
        assert invoke("trace", src, "--wasm", wasm, *files, *args) == trace
        if meter:
            # Even the guest run with no initialized input must deny.
            r = meter.run([[] for _ in limits], [lengths[0], *args, *lengths[1:]])
            assert r.status == r.loads == r.stores == 0
            assert report(trace)["ops"] == r.ops


def preflight(src, wasm, caps, steps, cells):
    program = """
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {load, loadCertified} from './tools/plugin.mjs'
const [file, source, lengths, steps, cells] = process.argv.slice(1)
const bytes = readFileSync(file)
const caps = lengths.split(',').map(Number)
const run = load(bytes)
const bound = loadCertified(bytes, source, caps, ['--pages','1','--ops','999999'])
const exact = [+steps,+cells,1,1]
assert.deepEqual(bound.quote.source, {steps: exact[0], cells: exact[1], frames: 1, calls: 1})
const guard = n => {
  const xs = Array(n)
  if (n) Object.defineProperty(xs, 0, {get() { throw Error('read before admission') }})
  return xs
}
const denied = {status: 0, sent: null, spent: 0, remaining: 1}
for (let i = 0; i < caps.length; ++i) {
  const ns = caps.map(n => Math.min(n, 1))
  ns[i] = caps[i] + 1
  assert.deepEqual(run(ns.map(guard), exact), denied)
}
for (let i = 0; i < 3; ++i) {
  const short = exact.slice()
  short[i]--
  assert.deepEqual(bound(caps.map(guard), short), denied)
}
"""
    subprocess.run([NODE, "--input-type=module", "-e", program, wasm, src,
                    csv(caps), str(steps), str(cells)],
                   cwd=ROOT, check=True, timeout=15, env=dict(os.environ, LORENZ=str(CLI)))


def gather():
    return (EX / "gather-valid.lorlib").read_text().removeprefix("export gatherValid;")


def replacements(tmp):
    # Client aliases, capacities and prices refer to positions. A zero
    # table shares its starting address with the first index, never its data.
    old, new = tmp / "lookup.lorlib", tmp / "other.lorlib"
    old.write_text("export gatherValid;\n" + gather())
    new.write_text(old.read_text().replace("table", "values").replace("indexes", "positions"))
    src = tmp / "lookup.lor"
    for table, indexes in [([8, 7, 9], [2]), ([], [0, 0, 1]), ([5], []), ([], [])]:
        limits = (len(table), len(indexes))
        src.write_text(f"""use "lookup.lorlib";
plugin gatherValid(t,q) upto ({csv(limits)})
  budget steps 6*len(q) + 7 width len(q) publish with quota(Calls);
""")
        expect("identical admission gates", invoke("relink", src, old, new))
        out = [table[i] for i in indexes] if all(i < len(table) for i in indexes) else None
        price_at = (6*len(indexes)+11, len(table)+2*len(indexes), None)
        for extra in ((), ("--replace", old, new)):
            wasm = tmp / f"lookup-{limits[0]}-{limits[1]}-{len(extra)}.wasm"
            meter, bill = checked(src, wasm, limits, extra)
            rows, replies = [], []
            for _, reads in compare(src, wasm, extra, meter, bill, rows, replies,
                                    [table, indexes], [], price_at, out, full=False):
                if not table:
                    assert reads == [(1, 4*i) for i in range(len(indexes))]
            if limits == (0, 3):
                expect("length 1 exceeds plugin limit 0",
                       invoke("price", src, 1, 1, *extra, reject=True))
                rows.append(([[9], [0]], [MASK, MASK, 1, 1], True))
                replies.append(dict(status=0, sent=None, spent=0, remaining=1))
            if NODE:
                assert engine(wasm, rows) == replies
        if limits == (3, 1):
            # Keep the same maximum, total size and provider. The submitted
            # module must still have the right bound and offset per reader.
            src.write_text(src.read_text().replace("(3,1)", "(1,3)"))
            invoke("certify", src, wasm, *extra, reject=True)


def pipeline(tmp):
    # Each pass emits a different external reader. The last odd pass can
    # determine the split, or all odd passes can leave their buffer empty.
    src = tmp / "passes.lor"
    head = INDEPENDENT.split("plugin copy upto")[0]
    for limits in ((2, 5, 1, 8, 3), (0, 5, 0, 8), (0, 5, 0)):
        n = len(limits)
        wasm = tmp / f"passes{n}.wasm"
        src.write_text(head + f"plugin copy upto ({csv(limits)})" +
                       " then takeRight"*(n-1) + " publish with quota(Calls);")
        meter, bill = checked(src, wasm, limits, widths=limits)
        if meter:
            assert meter.cuts == tuple(range(1, n+1))
        rows, replies = [], []
        for ns in (limits, [min(x, 1) for x in limits], [0]*n):
            readers = [[i+1]*k for i, k in enumerate(ns)]
            cells = sum(ns) + max(a+b for a, b in zip(ns, ns[1:]))
            steps = 6*sum(ns) + 12*n + 2
            price_at = (steps, cells, csv(ns[:-1]))
            for r, reads in compare(src, wasm, (), meter, bill, rows, replies, readers, [],
                                    price_at, readers[-1], full=ns == limits):
                assert reads == [(i, 4*j) for i, k in enumerate(ns) for j in range(k)]
                assert r.stores == sum(ns)
            if NODE and ns == limits:
                preflight(src, wasm, limits, steps, cells)
        if NODE:
            assert engine(wasm, rows) == replies
        overflows(tmp, src, wasm, meter, limits, ["xs"] + ["ys"]*(n-1))


def indexed(tmp):
    # The second table is private. Only its index list takes another slot.
    src, wasm = tmp / "indexed.lor", tmp / "indexed.wasm"
    src.write_text(gather() + """
plugin gatherValid(t,q) upto (4,3,2) then gatherValid(a,z) publish with quota(Calls);
""")
    meter, bill = checked(src, wasm, (4, 3, 2), widths=(3, 2))
    if meter:
        assert meter.cuts == (2, 3)
    rows, replies = [], []
    for readers, out in [([[5, 7, 9, 3], [3, 1, 2], [2, 0]], [9, 3]),
                         ([[5], [1], [0]], None), ([[8], [0], [2]], None)]:
        n, p, q = map(len, readers)
        price_at = (6*(p+q)+20, n+2*(p+q), p)
        for _, reads in compare(src, wasm, (), meter, bill, rows, replies, readers, [],
                                price_at, out, full=False):
            if readers[1] == [1]:
                assert reads == [(1, 0)]  # Stop before touching the final selector.
    if NODE:
        assert engine(wasm, rows) == replies
    src.write_text(src.read_text().replace("(4,3,2)", "(4,3,4294967296)"))
    expect("32-bit input word count for reader 'z'", invoke("check", src, reject=True))


def handoff(tmp):
    # The first provider publishes a loose width, the replacement a tight
    # one. Both can cap the private width again at the second word argument.
    old, new = tmp / "copies.lorlib", tmp / "tight.lorlib"
    old.write_text(COPIES.replace("steps infer", "budget steps 6*n + 20 width 2*n"))
    new.write_text(old.read_text().replace("width 2*n", "width n").replace("requested", "count"))
    src = tmp / "select.lor"
    src.write_text('use "copies.lorlib";\n' + gather() + """
plugin copies upto (3,7) width <= arg(1)
  then gatherValid publish with quota(Calls);
""")
    expect("admission preserved", invoke("relink", src, old, new))
    expect("cannot prove identical admission",
           invoke("relink", src, old, new, "--same", reject=True))
    for factor, extra in ((2, ()), (1, ("--replace", old, new))):
        wasm = tmp / f"select{factor}.wasm"
        meter, bill = checked(src, wasm, (3, 7), extra, widths=(3*factor, 7))
        rows, replies = [], []
        for n, indexes, tag, request in [(3, [2, 0, 1, 2, 2, 0, 1], MASK, 7),
                                         (3, [1], 31, 1), (1, [0], 31, 1), (0, [], 0, 0)]:
            # Index 1 still points at old bytes after the first request.
            width = min(n*factor, request)
            actual = min(n, request)
            p = len(indexes)
            price_at = (6*(n+p)+33, n+2*p+width, width)
            out = [tag]*p if all(i < actual for i in indexes) else None
            for r, reads in compare(src, wasm, extra, meter, bill, rows, replies,
                                    [[0]*n, indexes], [tag, request], price_at, out,
                                    priced=True, full=p == 7):
                want = []
                for j, i in enumerate(indexes):
                    want.append((1, 4*j))
                    if i < actual:
                        want.append((2, 4*i))
                assert reads == want
                assert r.stores == actual + sum(i < actual for i in indexes)
        if NODE:
            assert engine(wasm, rows) == replies
        if meter:
            # A changed offset in the second helper is still well typed.
            data = wasm.read_bytes()
            for op, offset, why in [(0x28, meter.buffers[0][0], "input"),
                                    (0x36, meter.scratch, "scratch")]:
                site = bytes([op, 2, offset])
                assert data.count(site) == 1
                bad = data.replace(site, bytes([op, 2, offset + 4]))
                reject(lambda: Module(bad), f"invalid pipeline {why} offset")


def syntax(tmp):
    # A denied CSV still needs well-formed words.
    malformed = csv([0]*128) + ",bad"
    expect("expected a nonnegative decimal word",
           invoke("run", COMPACT, "-", "--reader", malformed, "--reader", "-",
                  MASK, MASK, 1, 1, reject=True))
    src = tmp / "syntax.lor"
    (tmp / "gather-valid.lorlib").write_bytes((EX / "gather-valid.lorlib").read_bytes())
    original = (EX / "gather.lor").read_text()
    for shape, reason in [("()", "expected 2 reader capacities"),
                          ("(1)", "expected 2 reader capacities"),
                          ("(1,2,3)", "expected 2 reader capacities"),
                          ("(1,)", "expected 2 reader capacities"),
                          ("(-1,2)", "32-bit input word count for reader 'table'"),
                          ("(1,4294967296)", "32-bit input word count for reader 'indexes'"),
                          ("(1,2) then gatherValid", "expected 3 reader capacities"),
                          ("(1,2,3,4) then gatherValid", "expected 3 reader capacities")]:
        src.write_text(original.replace("upto 4096", "upto " + shape))
        expect(reason, invoke("check", src, reject=True))
    src.write_text(original.replace("upto 4096", "upto (4294967295, 0)"))
    expect(f"capacities=({MASK},0)", invoke("check", src))
    src.write_text((EX / "recent.lor").read_text().replace("upto 4096", "upto (3)"))
    expect("capacities=(3)", invoke("check", src))


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        tmp = Path(folder)
        wasm = tmp / "compact.wasm"
        meter, bill = checked(COMPACT, wasm, LIMITS)
        ranges(wasm, meter, bill)
        overflows(tmp, COMPACT, wasm, meter, LIMITS, ("times", "lows", "highs"))
        if NODE:
            preflight(COMPACT, wasm, LIMITS, 178960, 16384)
        replacements(tmp)
        pipeline(tmp)
        indexed(tmp)
        handoff(tmp)
        syntax(tmp)
    print("Checked positional capacities, replacement and denial before staging")
