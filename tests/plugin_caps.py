"""Check positional reader capacities on the same Wasm page, including empty regions."""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from plugin_chain import compare
from plugin_meter import MASK, Module
from plugin_queries import counts, price
from plugin_readers import wire
from plugins import EX, NODE, ROOT, WABT, engine, expect, invoke, report
from source import CLI

COMPACT = EX / "ranges-compact.lor"
LIMITS = (16000, 128, 128)
TARGET = ("--pages", 1, "--ops", 999999)


def csv(ns):
    return ",".join(map(str, ns))


def checked(src, wasm, limits, extra=()):
    args = (*TARGET, *extra)
    text = invoke("compile", src, wasm, *args)
    assert text == invoke("certify", src, wasm, *args)
    expect(f"capacities=({csv(limits)})", text)
    expect(f"scratch_offset={4*sum(limits)} ", text)
    bill = report(text)
    assert bill["pages"] == 1 and bill["ops"] < 1000000
    meter = Module(wasm.read_bytes()) if WABT else None
    if meter:
        assert meter.shaped and meter.caps == list(limits)
        assert meter.offsets == [4*sum(limits[:i]) for i in range(len(limits))]
        assert meter.scratch == 4*sum(limits)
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


def overflows(tmp, wasm, meter):
    args = [MASK, MASK, 1, 1]
    for i, name in enumerate(("times", "lows", "highs")):
        lengths = [1, 1, 1]
        lengths[i] = LIMITS[i] + 1
        why = f"reader '{name}' length {lengths[i]} exceeds plugin limit {LIMITS[i]}"
        expect(why, invoke("price", COMPACT, *lengths, reject=True))
        expect(why, invoke("target", COMPACT, "--lengths", csv(lengths), reject=True))
        expect(why, invoke("certify", COMPACT, wasm, "--lengths", csv(lengths),
                           "--quote-json", reject=True))

        inputs = [[0]*n for n in lengths]
        trace = invoke("trace", COMPACT, "--wasm", wasm, *wire(inputs), *args)
        expect("denied status=0 sent=none spent=0 remaining=1", trace)
        expect("work=0 cells=0 frames=0", trace)
        assert trace.splitlines()[0] == invoke("run", COMPACT, *wire(inputs), *args)
        files = []
        for j, words in enumerate(inputs):
            path = tmp / f"reader{j}"
            path.write_bytes(bytes(words))
            files.extend(["--reader-bytes" if j else "--bytes", path])
        assert invoke("trace", COMPACT, "--wasm", wasm, *files, *args) == trace
        if meter:
            # Even the guest run with no initialized input must deny.
            r = meter.run([[], [], []], [lengths[0], *args, *lengths[1:]])
            assert r.status == r.loads == r.stores == 0
            assert report(trace)["ops"] == r.ops
    # A denied CSV still needs well-formed words.
    malformed = csv([0]*128) + ",bad"
    expect("expected a nonnegative decimal word",
           invoke("run", COMPACT, "-", "--reader", malformed, "--reader", "-", *args, reject=True))


def preflight(wasm):
    program = """
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {load, loadCertified} from './tools/plugin.mjs'
const [file, source] = process.argv.slice(1)
const bytes = readFileSync(file)
const caps = [16000,128,128]
const run = load(bytes)
const bound = loadCertified(bytes, source, caps, ['--pages','1','--ops','999999'])
const exact = [178960,16384,1,1]
assert.deepEqual(bound.quote.source, {steps: exact[0], cells: exact[1], frames: 1, calls: 1})
const guard = n => {
  const xs = Array(n)
  Object.defineProperty(xs, 0, {get() { throw Error('read before admission') }})
  return xs
}
const denied = {status: 0, sent: null, spent: 0, remaining: 1}
for (let i = 0; i < 3; ++i) {
  const ns = [1,1,1]
  ns[i] = caps[i] + 1
  assert.deepEqual(run(ns.map(guard), exact), denied)
  const short = exact.slice()
  short[i]--
  assert.deepEqual(bound(caps.map(guard), short), denied)
}
"""
    subprocess.run([NODE, "--input-type=module", "-e", program, wasm, COMPACT],
                   cwd=ROOT, check=True, timeout=15, env=dict(os.environ, LORENZ=str(CLI)))


def replacements(tmp):
    # Client aliases, capacities and prices refer to positions. A zero
    # table shares its starting address with the first index, never its data.
    old, new = tmp / "lookup.lorlib", tmp / "other.lorlib"
    body = (EX / "gather.lor").read_text().split("\nplugin ")[0]
    old.write_text("export gatherValid;\n" + body)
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


def syntax(tmp):
    src = tmp / "syntax.lor"
    original = (EX / "gather.lor").read_text()
    for shape, reason in [("()", "expected 2 reader capacities"),
                          ("(1)", "expected 2 reader capacities"),
                          ("(1,2,3)", "expected 2 reader capacities"),
                          ("(1,)", "expected 2 reader capacities"),
                          ("(-1,2)", "32-bit input word count for reader 'table'"),
                          ("(1,4294967296)", "32-bit input word count for reader 'indexes'"),
                          ("(1,2) then gatherValid", "capacities require a single stage")]:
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
        overflows(tmp, wasm, meter)
        if NODE:
            preflight(wasm)
        replacements(tmp)
        syntax(tmp)
    print("Checked positional capacities, replacement and denial before staging")
