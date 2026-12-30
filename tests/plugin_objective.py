"""Minimize the certified request cost while respecting the deployment limits."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import source
from plugin_chain import compare
from plugin_meter import MASK, Module
from plugins import EX, NODE, ROOT, WABT, engine, expect, invoke, report

FIXTURES = ROOT / "experiments/review/request"
ADC = FIXTURES / "adc.lor"
PACKET = FIXTURES / "packet.lor"
MIN = ("--min", "request-ops")


def costs(text):
    bill = report(text)
    return bill["ops"], bill["bytes"], int(text.split("guest_ops<=")[1])


def builds(tmp, src, options, default, preferred):
    # Generation and replay must quote exactly the bytes they select.
    plans = []
    for label, flags, expected in [("default", (), default), ("request", MIN, preferred)]:
        wasm = tmp / f"{src.stem}-{label}.wasm"
        text = invoke("compile", src, wasm, *options, *flags)
        assert text == invoke("target", src, *options, *flags)
        assert text == invoke("certify", src, wasm, *options)
        assert costs(text) == expected and wasm.stat().st_size == expected[1]
        quote = json.loads(invoke("certify", src, wasm, *options, "--quote-json"))
        assert quote["guest"]["ops"] == expected[2]
        plans.append((wasm, text, quote["source"]))
    (old, before, price), (new, after, same) = plans
    assert price == same and old.read_bytes() != new.read_bytes()
    assert before == invoke("target", src, *options, "--min", "ops")
    # A hard request limit could already force the new choice.
    cap = ("--request-ops", preferred[2])
    assert after == invoke("target", src, *options, *cap)
    assert after == invoke("target", src, *options, *MIN, *cap, "--candidate", old)
    invoke("certify", src, old, *options, *cap, reject=True)
    short = invoke("target", src, *options, *MIN, "--request-ops", preferred[2]-1, reject=True)
    expect(f"ceiling of {preferred[2]} guest operations", short)
    return old, new


def replay(src, files, cases):
    # Reuse each image on other shapes too. A ranking hint cannot change the ABI,
    # bypass a gate or specialize a program to one word argument.
    measured = []
    for wasm in files:
        bill = report(invoke("certify", src, wasm))
        meter = Module(wasm.read_bytes()) if WABT else None
        rows, replies = [], []
        for i, (readers, args, price, payload) in enumerate(cases):
            runs = list(compare(src, wasm, (), meter, bill, rows, replies, readers, args,
                                price, payload, full=i == 0, priced=bool(args)))
            if meter and i == 0:
                measured.append(runs[0][0].ops)
        if NODE:
            assert engine(wasm, rows) == replies
    if WABT:
        assert measured[1] < measured[0], measured


def adc(tmp):
    # The primary path sets the deployment ceiling. Speculating both calibration
    # formulas saves bytes, but costs seven extra operations per standby sample.
    shape = ("--lengths", "0,128")
    files = builds(tmp, ADC, shape, (94273, 375, 5697), (94273, 395, 4801))
    assert costs(invoke("target", ADC, *shape, "--baseline")) == (94273, 413, 5057)
    assert costs(invoke("target", ADC, *shape, *MIN, "--bytes", 394)) == (94273, 375, 5697)
    assert costs(invoke("target", ADC, *MIN, "--lengths", "0,0")) == (94273, 375, 65)
    expect("exceeds target limits", invoke("target", ADC, *shape, *MIN, "--bytes", 374, reject=True))
    expect("--lengths", invoke("target", ADC, *MIN, reject=True))
    expect("--min", invoke("certify", ADC, files[1], *shape, *MIN, reject=True))
    expect("duplicate --min", invoke("target", ADC, *shape, *MIN, "--min", "ops", reject=True))
    replay(ADC, files, [
        ([[], [0, 1023, 1024, 2047]*32], [], (2185, 256, None), [0, 5000, 0, 3300]*32),
        ([[MASK], [0]], [], (26, 3, None), [MASK]),
        ([[], []], [], (9, 0, None), []),
    ])


def scalar_route(tmp):
    # A three-stage pipeline with one length, no word arguments and no data.
    src, wasm = EX / "framed-histogram.lor", tmp / "frame.wasm"
    default = invoke("compile", src, wasm, "--lengths", 0)
    ops, _, request = costs(default)
    args = ("target", src, *MIN, "--lengths", 0, "--candidate", wasm)
    assert invoke(*args, "--ops", ops, "--request-ops", request) == default
    expect("exceeds target limits", invoke(*args, "--ops", ops-1, reject=True))
    expect("--request-ops allows", invoke(*args, "--request-ops", request-1, reject=True))
    expect("rejected", invoke("target", ADC, *MIN, "--lengths", "0,0", "--candidate", wasm,
                              reject=True))


def packet(tmp):
    # The byte cap permits one expansion. Removing the validator back edge
    # saves 9*n operations, expanding the encoder saves 27*min(n, count).
    cap = ("--bytes", 840)
    shape = ("--lengths", 2048, "--words", 8)
    options = (*cap, *shape)
    files = builds(tmp, PACKET, options, (471171, 831, 214131), (508035, 717, 195915))
    assert costs(invoke("target", PACKET, *shape, *MIN)) == (452739, 855, 195699)
    assert costs(invoke("target", PACKET, *options, *MIN, "--ops", 508034)) == (471171, 831, 214131)
    both = (*MIN, *options, "--request-ops", 195915)
    assert costs(invoke("target", PACKET, *both, "--ops", 508035)) == (508035, 717, 195915)
    expect("ceiling of 214131", invoke("target", PACKET, *both, "--ops", 508034, reject=True))

    def pick(n, *words):
        return costs(invoke("target", PACKET, *MIN, *cap, "--lengths", n, *words))

    assert pick(2048, "--words", 682) == (508035, 717, 299037)
    assert pick(2048, "--words", 683) == (471171, 831, 299181)
    assert pick(2048, "--words", 0) == (508035, 717, 194691)
    assert pick(2048) == pick(2048, "--words", MASK) == (471171, 831, 471171)
    assert pick(0, "--words", 0) == (471171, 831, 131)
    assert pick(3, "--words", 1) == (471171, 831, 569)  # tie with both loops active
    for bad in ("-", "8,9"):
        expect("--words expects 1", invoke("target", PACKET, *MIN, "--lengths", 1,
                                           "--words", bad, reject=True))
    data = [1, 65536, 71948, 2, 59, 512, 58, 0] + [0]*2040
    price = (96841, 2096, 8)
    replay(PACKET, files, [
        ([data], [8], price, [1, 128, 128, 4, 140, 178, 4, 2, 59, 128, 4, 58, 0]),
        ([data[:-1] + [60]], [8], price, None),  # invalid second beyond the prefix
        ([[65536]], [MASK], (22659, 7, 1), [128, 128, 4]),
        ([[]], [0], (22553, 0, 0), []),
    ])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lorenz", type=Path, default=ROOT / ".lake/build/bin/lorenz")
    source.CLI = parser.parse_args().lorenz.resolve()
    with TemporaryDirectory() as folder:
        tmp = Path(folder)
        adc(tmp)
        scalar_route(tmp)
        packet(tmp)
    print(f"Checked request ranking and publication (Node={bool(NODE)}, WABT={bool(WABT)})")
