"""Does a cheaper replacement change which report reaches the host?"""
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2] / "tests"))
from plugin_csv import check_sent
from plugin_meter import Module
from plugin_readers import compare_meter, wire
from plugins import WABT, engine, expect, invoke, report

SAMPLES = [1, 7, 5, 11]
TIMELINE = [1, 0, 7, 0, 11, 11]
ALARM = [0, 11]


def check(folder, entry, provider, rate, faulty=False):
    original = folder / "monitor.lorlib"
    swap = () if provider == original else ("--replace", original, provider)
    if swap:
        invoke("check", provider, "--against", original)
        expected = "identical admission gates" if rate == 12 else "admission preserved"
        expect(expected, invoke("relink", entry, original, provider))

    wasm = folder / f"{entry.stem}-{provider.stem}.wasm"
    caps = ("--pages", 2, "--allow", "Calls=1")
    target = invoke("compile", entry, wasm, *swap, *caps)
    assert invoke("certify", entry, wasm, *swap, *caps) == target
    bill = report(target)
    meter = Module(wasm.read_bytes()) if WABT else None
    for d, s in [(0, 0), (4, 0), (0, 4), (3, 7), (10080, 0), (0, 10080)]:
        price = invoke("price", entry, d, s, *swap)
        expect(f"steps<={rate*d + 5*s + 37} cells<={2*d + s + 2} frames<=1", price)

    rows, answers = [], []

    def attempt(arrays, args, ack):
        params = [*wire(arrays), *args, *([] if ack else ["--refuse"])]
        trace = invoke("trace", entry, *params, *swap)
        flag, text = re.search(r"status=(\d) sent=(\S+)", trace).groups()
        status, sent = int(flag), None if text == "none" else json.loads(text)
        spent = int(status in (3, 4))
        reply = dict(status=status, sent=sent, spent=spent, remaining=args[3] - spent)
        check_sent(trace, reply)
        compare_meter(meter, bill, arrays, args, ack, status, sent, trace)
        if status == 0:
            expect("work=0 cells=0 frames=0", trace)
        rows.append((arrays, args, ack))
        answers.append(reply)
        return status, sent

    def request(steps, cells, samples=SAMPLES, *, modes=("detail", "summary"), calls=1, ack=True):
        # The host supplies authorized modes in preference order.
        # Only a denied gate permits a second attempt at the same grant.
        statuses, sent = [], None
        for mode in modes:
            arrays = {"detail": [samples, []], "summary": [[], samples]}[mode]
            status, sent = attempt(arrays, [steps, cells, 1, calls, 7], ack)
            statuses.append(status)
            if status != 0:
                break
        return statuses, sent

    routed = request(81, 10)
    assert routed == (([4], TIMELINE) if rate == 11 else ([0, 4], ALARM))
    assert request(81, 10, modes=("detail",)) == (([4], TIMELINE) if rate == 11 else ([0], None))
    assert request(85, 10, modes=("summary",)) == ([4], ALARM)
    assert request(85, 10, modes=()) == ([], None)
    assert request(85, 10) == ([4], TIMELINE)
    assert request(85, 9) == ([0, 4], ALARM)
    assert request(57, 6) == ([0, 4], ALARM)
    assert request(56, 6) == request(57, 5) == ([0, 0], None)
    assert request(85, 10, calls=0) == ([2], None)
    assert request(85, 10, calls=2, ack=False) == ([3], TIMELINE)
    assert request(57, 6, calls=2, ack=False) == ([0, 3], ALARM)
    assert attempt([[1], [2]], [85, 10, 1, 1, 7], True) == (1, None)
    invalid = [1, 7, 5, 65536]
    bad = request(57, 6, invalid)
    assert bad == (([0, 4], [0, 65536]) if faulty else ([0, 1], None))
    if not faulty:
        assert request(85, 10, invalid) == request(85, 10, invalid, calls=0) == ([1], None)
    # Replay the source's decisions on one reused Node instance.
    assert engine(wasm, rows) == answers
    print(entry.stem, provider.stem, "at 81 steps", routed, "out of range", bad)


def main(folder):
    for name in ("monitor.lor", "monitor.lorlib", "branch.lorlib"):
        (folder / name).write_bytes((HERE / name).read_bytes())
    fixed = folder / "monitor.lor"
    inherited = folder / "inherited.lor"
    inherited.write_text('use "monitor.lorlib"; plugin monitor upto 10080 publish with quota(Calls);')
    original, branch = folder / "monitor.lorlib", folder / "branch.lorlib"
    for entry in (inherited, fixed):
        check(folder, entry, original, 12)
        check(folder, entry, branch, 11 if entry == inherited else 12)
    weaker = folder / "weaker.lorlib"
    weaker.write_text(original.read_text().replace(" & (peak <= 65535)", ""))
    check(folder, fixed, weaker, 12, faulty=True)


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        main(Path(tmp))
