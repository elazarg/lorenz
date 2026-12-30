"""Compare ordered attempts with the source, submitted bytes and an independent meter."""
import argparse
from itertools import product
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import source
from plugin_alarms import N, packet
from plugin_meter import MASK, Module
from plugins import EX, WABT, expect, invoke, report


def decision(payload, ports, replies, credits, paid):
    log = []
    if not paid:
        return 0, log
    if payload is None:
        return 1, log
    for name, yes in zip(ports, replies, strict=True):
        if len(log) == credits:
            return 2, log
        log.append((name, yes))
        if yes:
            return 4, log
    return 3, log


def compare(src, wasm, meter, data, args, paid, payload, ports, replies, *, reader=None, swap=()):
    status, wanted = decision(payload, ports, replies, args[3], paid)
    sent = payload if wanted else None
    names = ",".join(f"{name}={'accepted' if yes else 'refused'}" for name, yes in wanted)
    refused = ",".join(name for name, yes in zip(ports, replies, strict=True) if not yes)
    flags = ("--decline", refused) if refused else ()
    wire = [",".join(map(str, data)) or "-"] if reader is None else ["--bytes", reader]
    trace = invoke("trace", src, "--wasm", wasm, *wire, *args, *flags, *swap)
    text = invoke("run", src, *wire, *args, *flags, *swap)
    assert text == trace.splitlines()[0]
    expect(f"status={status} sent={str(sent).replace(' ', '') if sent is not None else 'none'} "
           f"spent={len(wanted)} remaining={args[3]-len(wanted)} attempts=[{names}]", text)
    if meter:
        attempts = []
        result = meter.run(data, [len(data), *args], replies, attempts=attempts, pending=True)
        assert (attempts, result.status, result.sent) == (wanted, status, sent)
        expect(f"ops={result.ops} stack={result.stack} control={result.control}", trace)
    return tuple(map(int, re.search(r"work=(\d+).*\nops=(\d+)", trace).groups()))


def alarms(tmp):
    path = EX / "alarm-fallback.lor"
    wasm = tmp / "alarm.wasm"
    ports = ["primary", "backup"]
    flags = ("--pages", 1, "--lengths", 4, "--words", "80,4", "--allow", "Calls=2")
    built = invoke("compile", path, wasm, *flags)
    assert built == invoke("certify", path, wasm, *flags)
    q = json.loads(invoke("certify", path, wasm, *flags, "--quote-json"))
    assert q["ports"] == ports and q["source"] == dict(steps=3992, cells=8, frames=1, calls=2)
    assert q["guest"]["ops"] == 8077
    expect("Calls<=2", invoke("price", path, 4, "--words", "80,4"))
    expect("requires", invoke("target", path, "--ops", 1120632, reject=True))
    invoke("certify", path, wasm, *flags, "--request-ops", 8076, reject=True)
    invoke("target", path, *flags, "--min", "request-ops", "--candidate", wasm)
    expect("Calls needs 2", invoke("target", path, "--allow", "Calls=1", reject=True))
    plain = tmp / "plain.wasm"
    old = report(invoke("compile", EX / "alarms.lor", plain))
    assert old["ops"] + 8 == report(built)["ops"] == 1120633
    invoke("certify", path, plain, reject=True)
    invoke("certify", EX / "alarms.lor", wasm, reject=True)
    meter = Module(wasm.read_bytes()) if WABT else None
    samples, amounts = [24, 104, 17, 99], {}
    for calls, yes, backup in product([0, 1, 2, MASK], (False, True), (False, True)):
        cost = compare(path, wasm, meter, samples, [3992, 8, 1, calls, 80, 4],
                       True, [0, 1, 3], ports, [yes, backup])
        amounts[calls, yes, backup] = cost
    assert amounts[0, False, False] == (168, 425)
    assert amounts[1, False, True] == (170, 433)
    assert amounts[2, True, True] == (169, 429)
    assert amounts[2, False, True] == amounts[2, False, False] == (171, 437)
    for index in range(3):
        args = [3992, 8, 1, 2, 80, 4]
        args[index] -= 1
        compare(path, wasm, meter, samples, args, False, None, ports, [False, True])
    for slots in (1, 2, 4):
        compare(path, wasm, meter, samples, [3992, 4+slots, 1, 2, 80, slots],
                True, packet(samples, 80, slots), ports, [False, True])
    data = [0]*(N-255) + [255]*255
    reader = tmp / "sample"
    reader.write_bytes(bytes(data))
    compare(path, wasm, meter, data, [29*N+3876, N+256, 1, 2, 80, 256],
            True, packet(data, 80, 256), ports, [False, True], reader=reader)
    for names in ("primary,primary", "unknown", "primary,"):
        expect("distinct", invoke("trace", path, "-", 3876, 2, 1, 2, 0, 2,
                                  "--decline", names, reject=True))
    expect("attempts=[primary=refused,backup=refused]",
           invoke("run", path, "-", 3876, 2, 1, 2, 0, 2, "--refuse"))


def alternative(tmp):
    src, provider = tmp / "service.lor", tmp / "decode-frame.lorlib"
    provider.write_bytes((EX / provider.name).read_bytes())
    client = (EX / "receive.lor").read_text()
    ports = ["local", "mirror", "archive"]

    def route(names):
        src.write_text(client.replace("publish with", "publish to " + " else ".join(names) + " with"))

    for names in (["a", "a"], ["a", "b", "a"], ["0"], ["a", "else"],
                  ["with"], [f"p{i}" for i in range(17)]):
        route(names)
        invoke("check", src, reject=True)
    route(ports)
    expect("steps<=63 cells<=12 frames<=1 Calls<=3", invoke("price", src, 6))
    fast, alias = EX / "decode-frame-fast.lorlib", tmp / "alias.lorlib"
    alias.write_text(provider.read_text().replace("wire", "input"))
    for i, flags in enumerate([(), ("--baseline", "--packed"), ("--replace", provider, fast),
                               ("--replace", provider, alias, "--same", "--packed")]):
        wasm = tmp / f"build-{i}.wasm"
        compiled = invoke("compile", src, wasm, *flags, "--pages", 1)
        certify = tuple(x for x in flags if x != "--baseline")
        assert compiled == invoke("certify", src, wasm, *certify, "--pages", 1)
        meter = Module(wasm.read_bytes()) if WABT else None
        swap = tuple(x for x in certify if x != "--packed")
        for n in range(5):
            for accepted in range(4):
                replies = [i == accepted for i in range(len(ports))]
                compare(src, wasm, meter, [42, 0, 0, 7, 0, 1], [63, 12, 1, n],
                        True, [42, 0, 7], ports, replies, swap=swap)
        compare(src, wasm, meter, [0, 1], [31, 4, 1, 2], True, [], ports, [False, True, False], swap=swap)
        compare(src, wasm, meter, [0, 2], [31, 4, 1, 3], True, None, ports, [False]*3, swap=swap)
        route(ports[::-1])
        invoke("certify", src, wasm, *certify, reject=True)
        route(ports)
        # A valid module with a changed call index or a changed cost threshold
        # must fail the independent reader.
        body = wasm.read_bytes()
        for part, bad in [(b"\x10\x01\x04\x40\x41\x04", b"\x10\x00\x04\x40\x41\x04"),
                          (b"\x20\x04\x41\x03\x49", b"\x20\x04\x41\x02\x49")]:
            assert body.count(part) == 1
            wrong = tmp / "other.wasm"
            wrong.write_bytes(body.replace(part, bad))
            invoke("certify", src, wrong, *certify, reject=True)
            invoke("target", src, *flags, "--candidate", wrong, reject=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lorenz", type=Path, default=source.ROOT / ".lake/build/bin/lorenz")
    source.CLI = parser.parse_args().lorenz.resolve()
    with TemporaryDirectory() as folder:
        alarms(Path(folder))
        alternative(Path(folder))
    print(f"Checked ordered offers, swaps, quotes and exact costs (WABT={bool(WABT)})")
