"""Check histogram payloads in Node and compare certified deployment budgets."""
from collections import Counter
from functools import cache
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "tests"))
from plugin_csv import check_sent
from plugin_meter import Module
from plugins import EX, MASK, engine, expect, invoke, report

RESCAN = HERE / "rescan.lor"
BYTE = HERE / "bytes.lor"
LIMITS = ("--pages", 1, "--ops", 999_999)
SMALL = [0, 1, 0, 3, 2, 5, 1, 0] * 8
FULL = list(range(256)) * 16


def histogram(keys, strict):
    counts = Counter(keys)
    if strict and any(k > 255 for k in counts):
        return None
    return [counts[i] for i in range(256 if strict else len(keys))]


def check(tmp, source):
    binary = tmp / source.with_suffix(".wasm").name
    limits = ("--pages", 1) if source == RESCAN else LIMITS
    deployment = report(invoke("compile", source, binary, *limits))
    meter = Module(binary.read_bytes())
    if source == RESCAN:
        expect("exceeds target limits", invoke("target", source, *LIMITS, reject=True))

    @cache
    def quote(n):
        return json.loads(invoke("certify", source, binary, *limits, "--lengths", n, "--quote-json"))

    if source == RESCAN:
        # A per-request cap can still cover shorter inputs to the control.
        assert quote(222)["guest"]["ops"] < 1_000_000 <= quote(223)["guest"]["ops"]

    requests, answers = [], []

    def add(keys, short=None, calls=1, ack=True):
        q = quote(len(keys))
        src = q["source"]
        args = [src["steps"], src["cells"], 1, calls]
        payload = histogram(keys, source == BYTE)
        if short is not None:
            args[short] -= 1
            status = 0
        elif payload is None:
            status = 1
        elif not calls:
            status = 2
        else:
            status = 4 if ack else 3
        spent = int(status >= 3)
        reply = dict(status=status, sent=payload if spent else None, spent=spent, remaining=calls-spent)
        requests.append((keys, args, ack))
        answers.append(reply)

        # Never replay the full quadratic control in an interpreter.
        if len(keys) > len(SMALL):
            return
        csv = ",".join(map(str, keys)) or "-"
        flags = () if ack else ("--refuse",)
        trace = invoke("trace", source, "--wasm", binary, csv, *args, *flags)
        check_sent(trace, reply)
        result = meter.run(keys, [len(keys), *args], ack, limit=q["guest"]["ops"], pending=source != RESCAN)
        assert (result.status, result.sent) == (status, reply["sent"])
        expect(f"ops={result.ops} ", trace)
        if not status:
            expect("work=0 cells=0 frames=0", trace)
            assert result.loads == result.stores == 0
        return result.ops, result.loads, result.stores

    measured = add(SMALL)
    sample = [2, 0, 2, 9]
    for keys in [sample, [255, 0, 255, 128], [0, 256, 0], [MASK, 1], [], [0], FULL]:
        add(keys)
    for axis in range(3):
        add(sample, short=axis)
    add(sample, calls=0)
    add(sample, ack=False)
    assert engine(binary, requests) == answers

    q = quote(len(FULL))
    src, guest = q["source"], q["guest"]
    assert (guest["ops"] < 1_000_000) == (source != RESCAN)
    caps = (src["steps"], src["cells"], guest["bytes"], guest["pages"], guest["ops"], deployment["ops"])
    return caps, measured


def table(columns, rows):
    print("| Program | " + " | ".join(columns) + " |")
    print("| --- |" + " ---: |"*len(columns))
    for name, values in rows:
        print(f"| {name} | " + " | ".join(f"{x:,}" for x in values) + " |")


if __name__ == "__main__":
    caps, traces = [], []
    with TemporaryDirectory() as tmp:
        for label, source in [("Rescan", RESCAN), ("Update", EX / "histogram.lor"), ("Byte bins", BYTE)]:
            bounds, measured = check(Path(tmp), source)
            caps.append((label, bounds))
            traces.append((label, measured))
    table(["Steps", "Cells", "Bytes", "Pages", "Ops cap at 4,096", "Deployment cap"], caps)
    print("\n### Measured on 64 keys\n")
    table(["Guest ops", "Loads", "Stores"], traces)
