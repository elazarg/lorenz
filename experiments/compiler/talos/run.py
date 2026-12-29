"""Differential replay of two certified frame decoders. Run from the Lorenz root."""
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path("tests").resolve()))
from plugin_meter import MASK, Module, Result
from plugins import ENTRY, SWAP, cli_run, engine, expect, invoke, report, wire
from wabt import instrument, replay

PROBE = Path(__file__).with_name("Probe.lean")
LIMIT = 4096
SCRATCH = 4 * LIMIT
CAPS = ("--ops", 151599, "--pages", 1, "--allow", "Calls=1")


def cases():
    # Construct inputs after both builds. Scratch may have a valid prefix
    # even if the last word invalidates the frame or no credit is available.
    def case(name, xs, status, scratch=(), budget=None):
        n = len(xs)
        args = budget or [8*n + 11, 2*n, 1, 1]
        return name, (xs, args, status != 3), status, scratch

    payload = [42, 0, 7]
    xs = wire(payload)
    yield case("exact", xs, 4, payload)
    yield case("replacement-only price", xs, 0, budget=[53, 12, 1, 1])
    yield case("short steps", xs, 0, budget=[58, 12, 1, 1])
    yield case("short cells", xs, 0, budget=[59, 11, 1, 1])
    yield case("short frames", xs, 0, budget=[59, 12, 0, 1])
    yield case("no calls", xs, 2, payload, [59, 12, 1, 0])
    yield case("refused", xs, 3, payload, [59, 12, 1, 2])
    wide = [MASK, 0, 0x80000000, 0, 17]
    yield case("unsigned", wire(wide), 4, wide, [MASK]*4)
    yield case("empty publication", [0, 1], 4)
    yield case("empty refusal", [0, 1], 3)
    yield case("empty input", [], 1)
    yield case("lone escape", [8, 0], 1, [8])
    yield case("trailing word", [7, 0, 1, 2], 1, [7])
    yield case("bad escape", [0, 2], 1, budget=[27, 4, 1, 0])
    yield case("at capacity", [9, 0, 3] + [7]*(LIMIT-3), 1, [9])
    yield case("over capacity", [7]*(LIMIT-1) + [0, 1], 0)


def talos(path, rows, bill):
    def csv(xs):
        return ",".join(map(str, xs)) or "-"

    manifest = path.with_suffix(".inputs")
    tests = [f"{csv(xs)}|{csv([len(xs), *args])}|{int(ack)}" for xs, args, ack in rows]
    manifest.write_text("\n".join(tests))
    cmd = ["lean", "-j1", "--run", PROBE, path, manifest, str(SCRATCH)]
    output = subprocess.check_output(cmd, text=True, timeout=120)
    for line in output.splitlines():
        status, ops, stack, control, loads, slots, pages, data, log = line.split()
        written = list(map(int, data.split(","))) if data != "-" else []
        assert (int(slots), int(pages)) == (bill["locals"], bill["pages"])
        sent = None
        if log != "-":
            offset, data = log.split("|")
            assert int(offset) == SCRATCH
            sent = list(map(int, data.split(","))) if data else []
        yield Result(int(status), sent, int(ops), int(stack), int(control), int(loads), len(written)), written


def build(root, name, extra):
    file = root / (name + ".wasm")
    text = invoke("compile", ENTRY, file, *extra, *CAPS)
    checked = invoke("certify", ENTRY, file, *extra, *CAPS)
    assert text == checked
    expect(f"input<={LIMIT} words=0 steps<=8*n + 11 cells<=n + n frames<=1 Calls<=1", text)
    expect(f"input_offset=0 scratch_offset={SCRATCH} import=lorenz.publish", text)
    return file, extra, report(text)


def check(file, extra, bill, samples):
    meter = Module(file.read_bytes())
    assert (file.stat().st_size, meter.locals, meter.pages) == (bill["bytes"], bill["locals"], bill["pages"])
    path = file.with_suffix(".wat")
    subprocess.run(["wasm2wat", "--no-debug-names", file, "-o", path], check=True)
    code = instrument(path.read_text())
    rows = [row for _, row, _, _ in samples]
    native = engine(file, rows)
    for sample, node, (external, written) in zip(samples, native, talos(path, rows, bill), strict=True):
        name, (xs, args, ack), status, scratch = sample
        key = (file.stem, name)
        sent = list(scratch) if status >= 3 else None
        spent = int(sent is not None)
        remaining = args[3] - spent
        assert node == dict(status=status, sent=sent, spent=spent, remaining=remaining), key
        actual = meter.run(xs, [len(xs), *args], ack, limit=bill["ops"])
        assert (actual.status, actual.sent) == (status, sent), key
        assert actual.stack <= bill["stack"] and actual.control <= bill["control"], key
        assert (actual.loads, actual.stores) == (len(xs) if status else 0, len(scratch)), key
        assert actual == external and written == list(scratch), key
        observed = replay(code, xs, args, ack, SCRATCH, meter.locals, written)
        assert actual == observed, (key, actual, observed)
        if len(xs) <= LIMIT:
            trace = cli_run(ENTRY, xs, args, ack, extra)
        else:
            assert actual.ops == 6, key
            over = file.with_suffix(".wire")
            over.write_bytes(bytes(xs))
            trace = invoke("trace", ENTRY, "--bytes", over, *args, *extra)
        data = "none" if sent is None else json.dumps(sent, separators=(",", ":"))
        expect(f"status={status} sent={data} spent={spent} remaining={remaining}", trace)
        expect(f"ops={actual.ops} stack={actual.stack} control={actual.control}", trace)
        if name == "exact":
            print(f"{file.stem}: {actual.ops} ops on six words, certified limit {bill['ops']}")
    print(f"{file.stem}: {len(rows)} calls agreed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable Python assertions to check observations")
    with TemporaryDirectory() as folder:
        builds = [build(Path(folder), "original", ()), build(Path(folder), "replacement", SWAP)]
        assert builds[0][0].read_bytes() != builds[1][0].read_bytes()
        samples = list(cases())
        for build_result in builds:
            check(*build_result, samples)
