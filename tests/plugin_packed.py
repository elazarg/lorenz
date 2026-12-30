"""Compare packed and word layouts, including the last byte in memory."""
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import shutil

import plugin_packed_meter
from plugin_csv import check_sent
from plugin_meter import Module
from plugin_records import CSV, bursts, check, paths
from plugins import EX, NODE, WABT, engine, expect, invoke, report

SRC = EX / "paths32.lor"
N = 32768


def compare(tmp):
    byte, word = tmp / "bytes.wasm", tmp / "words.wasm"
    flags = ("--packed", "--pages", 1, "--lengths", N)
    built = invoke("compile", SRC, byte, *flags)
    assert built == invoke("certify", SRC, byte, *flags)
    expect("scratch_offset=32768 element_bytes=1", built)
    quote = json.loads(invoke("certify", SRC, byte, *flags, "--quote-json"))
    plain = invoke("compile", SRC, word, "--lengths", N)
    a, b = report(built), report(plain)
    assert (quote["elementBytes"], a["pages"], b["pages"]) == (1, 1, 4)
    assert quote["source"] == dict(steps=25*N+17, cells=2*N, frames=1, calls=1)
    for key in ("ops", "stack", "control", "locals"):
        assert a[key] == b[key] == quote["guest"][key]
    expect("pages=4", invoke("target", SRC, "--pages", 1, reject=True))
    invoke("certify", SRC, byte, reject=True)
    invoke("certify", SRC, word, "--packed", reject=True)
    invoke("target", SRC, *flags, "--candidate", word, reject=True)
    invoke("target", SRC, *flags, "--candidate", byte, "--min", "request-ops")
    invoke("target", SRC, *flags, "--allow", "Calls=0", reject=True)
    invoke("certify", SRC, byte, *flags, "--request-ops", a["ops"]-1, reject=True)
    invocation = ("trace", SRC, "--wasm", byte)
    args = ("255,0", 67, 4, 1, 1, CSV, "--refuse")
    assert invoke("trace", SRC, "--packed", *args) == invoke(*invocation, *args)
    expect("fit a byte", invoke("trace", SRC, "--packed", "256,0", 67, 4, 1, 1, CSV, reject=True))
    expect("fit a byte", invoke(*invocation, "256,0", 67, 4, 1, 1, CSV, reject=True))
    expect("status=0", invoke(*invocation, "256,0", 66, 4, 1, 1, CSV))

    batch = b"\xffab.csv\0" * (N // 8)
    rows = []
    for raw in [b"", b".csv\0", b"a.csv\0b.tsv\0", b"blank\0\0", batch, batch[:-1]+b"!"]:
        n = len(raw)
        rows.append((list(raw), [25*n+17, 2*n, 1, 1, CSV], True))
    for short in range(4):
        args = [25*N+17, 2*N, 1, 1, CSV]
        args[short] -= 1
        rows.append((list(batch), args, True))
    rows.append((list(batch), [25*N+17, 2*N, 1, 1, CSV], False))
    expected = []
    for xs, args, ack in rows:
        valid = paths(xs, CSV)
        n = len(xs)
        status = (0 if args[:3] != [25*n+17, 2*n, 1] else 1 if valid is None else
                  2 if args[3] == 0 else 4 if ack else 3)
        sent = list(valid) if status >= 3 else None
        reply = dict(status=status, spent=int(status >= 3), sent=sent, remaining=args[3]-int(status >= 3))
        expected.append(reply)
        path = tmp / "input"
        path.write_bytes(bytes(xs))
        def trace(binary):
            return invoke("trace", SRC, "--wasm", binary, "--bytes", path, *args,
                          *([] if ack else ["--refuse"]))
        text = trace(byte)
        check_sent(text, reply)
        assert trace(word) == text
        if WABT:
            reads, writes = [], []
            packed = Module(byte.read_bytes())
            r = packed.run(xs, [n, *args], ack, reads=reads, writes=writes, limit=a["ops"])
            assert (r.status, r.sent) == (status, sent)
            expect(f"ops={r.ops} stack={r.stack} control={r.control}", text)
            assert packed.itemsize == 1 and packed.scratch == N
            count = n if status else 0
            assert reads == [(0, i) for i in range(count)]
            # A discarded record lets the next record reuse its prefix.
            assert len(writes) == count and all(N <= i < N+count for i in writes)
            if n == N and status in (4, 1):
                assert writes == list(range(N, 2*N))
                assert r == Module(word.read_bytes()).run(xs, [n, *args], ack)
    if NODE:
        assert engine(byte, rows) == engine(word, rows) == expected


def limits(tmp):
    for flags in [("--packed",), ("--owner", "x", "--upto", 8), ("--word", "x")]:
        expect("--packed", invoke("target", SRC, "--packed", *flags, reject=True))
    expect("single-stage", invoke("target", EX/"framed-payout.lor", "--packed", reject=True))
    expect("scratch write", invoke("target", EX/"histogram.lor", "--packed", reject=True))
    for name in ("csv-column", "receive", "merge", "gather", "interleave-lengths", "bursts"):
        for extra in ((), ("--baseline",)):
            invoke("target", EX/f"{name}.lor", "--packed", *extra)
    path = tmp / "write.lor"
    rejected = ("256", "b + 1", "b - 1", "len(input)", "key", "(b & 127) + 129")
    accepted = ("b >> 1", "(b & 127) + 128", "b - min(b, key)")
    for expression in rejected + accepted:
        path.write_text(f"""stream test(mut array out, array input, word key) steps infer {{
  for b in input {{ emit out {expression}; finish out 0; }}
}}
plugin test upto 5 accept 1 publish with quota(Calls);""")
        invoke("target", path)
        if expression in rejected:
            expect("scratch write", invoke("target", path, "--packed", reject=True))
        else:
            invoke("target", path, "--packed")
    path.write_text("""stream test(mut array out, array input, word key) steps infer {
  for b in input { emit out (b + key) & 255; }
  let hit = 0;
  update out[0] as old = (old + 1) & 255 into hit;
}
plugin test upto 5 accept 1 publish with quota(Calls);""")
    binary = tmp / "update.wasm"
    invoke("compile", path, binary, "--packed")
    xs, args = [255, 0, 128], [100, 6, 1, 1, 256]
    want = dict(status=4, sent=[0, 0, 128], spent=1, remaining=0)
    check_sent(invoke("trace", path, "--wasm", binary, "255,0,128", *args), want)
    if NODE:
        assert engine(binary, [(xs, args, True)]) == [want]
    if WABT:
        v = Module(binary.read_bytes()).run(xs, [3, *args], pending=True)
        assert v.sent == want["sent"] and v.stores == v.loads == 4


if __name__ == "__main__":
    if WABT and shutil.which("wat2wasm"):
        plugin_packed_meter.copy()
        plugin_packed_meter.readers()
        plugin_packed_meter.pending()
    with TemporaryDirectory() as folder:
        limits(Path(folder))
        compare(Path(folder))
        check(Path(folder), bursts, (128, 17), packed=True)
    print(f"Checked packed byte memory against word runs (Node={bool(NODE)}, WABT={bool(WABT)})")
