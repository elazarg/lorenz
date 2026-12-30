"""Compare the typed source, certificate and independent instruction replay."""
from itertools import product
import json
from pathlib import Path
from random import Random
import re
from tempfile import TemporaryDirectory

from plugin_meter import MASK, Module
from plugins import EX, WABT, expect, invoke

APP = EX / "allowance.lor"
LIB = APP.with_suffix(".lorlib")
SAMPLE = [501, 2500, 733, 1200, 501, 700]
LIMITS = {501: 3500, 733: 1200}
SINKS = ["publish"]


def price(n, sinks=SINKS):
    return [n * (21*n + 48) + 1065 + 2*(len(sinks)-1), 5*n, 1]


def oracle(batch, table, args, sinks, declines):
    work, cells, frames, grant, control = args
    reads, offers = [], []
    n = len(batch)
    if n > 512 or any(x < y for x, y in zip([work, cells, frames], price(n, sinks))):
        return 0, None, reads, offers
    amounts = batch[1::2]
    if n % 2 or 0 in amounts or sum(amounts) != control:
        return 1, None, reads, offers
    totals = {}
    for key, amount in zip(batch[::2], amounts, strict=True):
        totals[key] = totals.get(key, 0) + amount
    for key in totals:
        if len(reads) == grant:
            return 2, None, reads, offers
        value = table.get(key)
        reads.append((key, value))
        if value is None or value == "abort":
            return (5 if value is None else None), None, reads, offers
    if any(v > table[k] for k, v in totals.items()):
        return 1, None, reads, offers
    packet = [x for k, v in totals.items() for x in (k, v, table[k]-v)]
    for port in sinks:
        if len(reads) + len(offers) == grant:
            return 2, packet if offers else None, reads, offers
        offers.append((port, port not in declines))
        if offers[-1][1]:
            return 4, packet, reads, offers
    return 3, packet, reads, offers


def compare(src, path, meter, batch, table, args, sinks=SINKS, declines=(), *, file=None, swap=()):
    status, sent, reads, offers = oracle(batch, table, args, sinks, declines)
    spent = len(reads) + len(offers)
    data = ["--bytes", file] if file else [",".join(map(str, batch)) or "-"]
    options = ["--decline", ",".join(declines)] if declines else []
    if table:
        options += ["--lookup", ",".join(f"{k}={v}" for k, v in table.items())]
    trace = invoke("trace", src, "--wasm", path, *data, *args, *options, *swap)
    assert invoke("run", src, *data, *args, *options, *swap) == trace.splitlines()[0]
    log = ",".join(f"{k}:{'missing' if v is None else 'aborted' if v == 'abort' else v}" for k, v in reads)
    attempts = ",".join(f"{p}={'accepted' if yes else 'refused'}" for p, yes in offers)
    packet = "none" if sent is None else str(sent).replace(" ", "")
    expect(f"status={status if status is not None else 'none'} sent={packet} spent={spent} "
           f"remaining={args[3]-spent} queries=[{log}] attempts=[{attempts}]", trace)
    if meter:
        seen, attempted = [], []
        result = meter.run(batch, [len(batch), *args], [p not in declines for p in sinks],
                           lookup=table, queries=seen, attempts=attempted, pending=True)
        assert (result.status, result.sent, seen, attempted) == (status, sent, reads, offers)
        expect(f"ops={result.ops} stack={result.stack} control={result.control}", trace)
    work, cells, frames, ops = map(int, re.search(r"work=(\d+) cells=(\d+) frames=(\d+)\nops=(\d+)", trace).groups())
    assert all(x <= y for x, y in zip([work, cells, frames], args))
    return work, ops


def samples(tmp):
    for baseline in (True, False):
        binary = tmp / ("plain.wasm" if baseline else "value.wasm")
        flags = ["--baseline"] if baseline else []
        built = invoke("compile", APP, binary, "--pages", 1, *flags)
        assert built == invoke("certify", APP, binary, "--pages", 1)
        meter = Module(binary.read_bytes()) if WABT else None
        for n in (0, 1, 2, 6, 120, 383, 384, 512):
            quote = json.loads(invoke("certify", APP, binary, "--lengths", n, "--quote-json"))
            assert quote["source"] == dict(zip(("steps", "cells", "frames", "calls"),
                                               [*price(n), min(256, 2*n//3) + 1], strict=True))
            limit = quote["guest"]["ops"]
            invoke("certify", APP, binary, "--lengths", n, "--request-ops", limit)
            invoke("certify", APP, binary, "--lengths", n, "--request-ops", limit-1, reject=True)
        if not baseline:
            expect("ops=8983944 bytes=857", built)
            expect("guest_ops<=2222", invoke("target", APP, "--lengths", 6, "--request-ops", 2222))
            expect("2222", invoke("target", APP, "--lengths", 6, "--request-ops", 2221, reject=True))
        for grant, declines in product(range(5), [(), SINKS]):
            measured = compare(APP, binary, meter, SAMPLE, LIMITS, [*price(6), grant, 4400], SINKS, declines)
            if not baseline and grant >= 3:
                assert measured == (538, 1197)
        for table in ({}, {501: 3500}, {733: "abort", 501: 1}, {501: 0, 733: MASK},
                      {501: 1, 733: 0}, {501: MASK, 733: MASK}):
            compare(APP, binary, meter, SAMPLE, table, [*price(6), 3, 4400])
        for i in range(3):
            args = [*price(6), 3, 4400]
            args[i] -= 1
            assert compare(APP, binary, meter, SAMPLE, LIMITS, args)[0] == 0
        compare(APP, binary, meter, SAMPLE * 86, LIMITS, [MASK, MASK, 1, 257, 4400 * 86])
        for batch, total in [([], 0), ([], 1), ([42], 0), ([0, 0], 0),
                             ([0, MASK, 0, 1], 0), ([MASK, MASK], MASK), (SAMPLE, 4401)]:
            compare(APP, binary, meter, batch, {0: MASK, MASK: MASK}, [*price(len(batch)), 3, total])
    rng = Random(1293)
    for _ in range(64):
        keys = [0, 1, 2**31, MASK]
        data = [x for _ in range(rng.randrange(10))
                for x in (rng.choice(keys), rng.randrange(1, 500))]
        table = {key: rng.choice([MASK, 600, "abort", 0]) for key in keys if rng.randrange(8)}
        compare(APP, binary, meter, data, table,
                [*price(len(data)), rng.randrange(7), sum(data[1::2])])
    data = [x for key in range(256) for x in (key, 1)]
    full = {key: key + 1 for key in range(256)}
    file = tmp / "payments"
    file.write_bytes(bytes(data))
    # The full quadratic batch runs in the host experiment. Keep Python replay small.
    compare(APP, binary, None, data, full, [*price(512), 257, 256], file=file)



def substitutions(tmp):
    src, provider = tmp / APP.name, tmp / LIB.name
    text, body = APP.read_text(), LIB.read_text()
    provider.write_text(body)
    sinks = ["check", "store"]
    src.write_text(text.replace("publish with", "publish to check else store with"))
    alias = tmp / "renamed.lorlib"
    alias.write_text(body.replace("rows", "records").replace("batch", "payments"))
    swap = ("--replace", provider, alias)
    invoke("check", src, *swap)
    alias.write_text(body.replace("dst", "resultArray"))
    flags = (*swap, "--same")
    binary = tmp / "route.wasm"
    invoke("compile", src, binary, *flags)
    expect("Calls<=6", invoke("price", src, 6, *flags))
    meter = Module(binary.read_bytes()) if WABT else None
    for calls, refused in product(range(6), [(), sinks[:1], sinks]):
        compare(src, binary, meter, SAMPLE, LIMITS, [*price(6, sinks), calls, 4400],
                sinks, refused, swap=flags)
    for old, new in [("emit dst x;", "emit dst 1;"),
                     ("emit dst x - amount;", "emit dst x + amount;")]:
        assert old in body
        alias.write_text(body.replace(old, new, 1))
        invoke("check", src, *flags[:-1])
        invoke("check", src, *flags, reject=True)
    for old, new in [("lookup limits", "lookup other"), ("key 0", "key 1"), ("into 2", "into 1"),
                     ("stride 3", "stride 4"), ("upto 256", "upto 255")]:
        src.write_text(text.replace(old, new))
        invoke("check", src)
        invoke("certify", src, tmp / "value.wasm", reject=True)


def diagnostics(tmp):
    src = tmp / APP.name
    for old, new, reason in [
        ("stride 3", "stride 0", "positive"),
        ("stride 3", "stride 1073741825", "address space"),
        ("key 0", "key 3", "key field"),
        ("into 2", "into 4", "reply field"),
        ("upto 256", "upto 1073741825", "address space"),
        ("then reportAllowance", "", "consumer"),
        ("lookup limits", "lookup publish", "publication destination"),
        ("publish with", "publish to one else limits with", "publication destination")
    ]:
        src.write_text(APP.read_text().replace(old, new))
        expect(reason, invoke("check", src, reject=True))
    for table in ("42", "42=7,42=8", "1=4294967296", "1=2,0=", "1=-1"):
        invoke("run", APP, "-", *price(0), 1, 0, "--lookup", table, reject=True)
    expect("requires a typed lookup", invoke("run", EX / "receive.lor", "-", 100, 0, 1, 0,
                                            "--lookup", "1=2", reject=True))
    expect("Calls needs 257", invoke("target", APP, "--allow", "Calls=256", reject=True))
    expect("single-stage", invoke("target", APP, "--packed", reject=True))


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        folder = Path(directory)
        samples(folder)
        substitutions(folder)
        diagnostics(folder)
    print(f"Checked typed replies, whole-batch validation, lookup order, balances and replacement (WABT={bool(WABT)})")
