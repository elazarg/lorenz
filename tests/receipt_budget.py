"""Exercise host read caps independently of machine bills. Run after lake build lorenz."""
from pathlib import Path
import re
import shutil
import sys
from tempfile import TemporaryDirectory

from wasm import MAX, NODE, SAMPLE, boundaries, call, engine, price, reference
from wasm_limits import CONST, GET, ZERO, Machine, decode_receipt, kernel

CAP = "--receipt-bytes"
HEADER = b"VR\x01\x00"


def bound(report):
    return int(re.search(r"\breceipt_bytes=(\d+)", report).group(1))


class Image(bytes):
    """Count the bytes requested by the independent Python receipt reader."""
    reads = 0

    def startswith(self, header):
        self.reads += len(header)
        return super().startswith(header)

    def __getitem__(self, key):
        value = super().__getitem__(key)
        self.reads += len(value) if isinstance(key, slice) else 1
        return value


def replay(src, wasm, cases, limit, floor=0):
    if NODE:
        expected = ["denied" if b[1] < floor else reference(src, b) for b in cases]
        assert engine(wasm, cases) == expected
    if shutil.which("wasm2wat"):
        machine = Machine(wasm)
        charges = []
        for args in cases:
            ptr, _ = machine.run(args)
            image = Image(machine.image)
            result = decode_receipt(image, ptr, args[1])
            assert (result is None) == (image.reads == 0)
            charges.append(image.reads)
        assert max(charges) == limit, (src, charges, limit)


def fit(src, wasm, n, *opts):
    passed = call("certify", src, wasm, *opts, CAP, n)
    assert bound(passed) == n
    if n:
        miss = call("certify", src, wasm, *opts, CAP, n-1, error=f"receipt_bytes<={n-1}")
        assert bound(miss) == n


def scale(root):
    for count, need in [(1, 15), (1500, 6015)]:
        src = root / f"drop-{count}.lor"
        wasm = src.with_suffix(".wasm")
        src.write_text(f"pool {{ repeat {count} {{ array a; push a 42; drop a; }} }}")
        assert bound(call("target", src)) == need
        opts = ("--ops", 10, "--pages", 1)
        call("compile", src, wasm, *opts, CAP, need-1, error="no validated candidate")
        assert not wasm.exists()
        report = call("compile", src, wasm, *opts, CAP, need)
        assert bound(report) == need and price(report)["ops"] == 10
        fit(src, wasm, need, *opts)
        replay(src, wasm, [(0, 2, 0), (6*count, 2, 0)], need)


def regions(root):
    cases = [(56, 7, 2), (56, 9, 2), (50, 9, 2), (46, 11, 2), (MAX, MAX, MAX)]
    for floor, need, opts in [(0, 30, ()), (9, 29, ("--from-header",))]:
        out = root / f"ingest-{floor}.wasm"
        forecasts = call("target", SAMPLE, *opts, CAP, need)
        assert all(bound(line) == need for line in forecasts.splitlines())
        assert bound(call("compile", SAMPLE, out, *opts, CAP, need)) == need
        call("target", SAMPLE, *opts, CAP, need-1, error="no validated candidate")
        fit(SAMPLE, out, need, *opts)
        replay(SAMPLE, out, cases, need, floor)
    source = Path("examples/quotas/results.lor")
    wasm = root / "published.wasm"
    opts = ("--from-header", "--allow", "Calls=3")
    call("compile", source, wasm, *opts, CAP, 73)
    fit(source, wasm, 73, *opts)
    replay(source, wasm, [(22, 4, 1), (22, 5, 1), (MAX, MAX, MAX)], 73, 5)


def submitted(root):
    src = root / "pool.lor"
    wasm = root / "external.wasm"
    src.write_text("pool {}")
    # The first demand is a legal 32-byte zero. A gap and the trailing
    # bytes are unreachable. Re-encoding the decoded record would charge 11.
    data = HEADER + bytes(12) + b"\x80"*31 + bytes(7) + bytes(100)
    wasm.write_bytes(kernel(CONST + b"\x10", arity=3, image=data))
    fit(src, wasm, 42)
    replay(src, wasm, [(0, 0, 0)], 42)
    # Explicit submissions must validate, but only the winner must fit.
    result = call("target", src, CAP, 11, "--candidate", wasm)
    assert bound(result) == 11 and "external-1" not in result

    # A padded publication payload has the same semantic value as the
    # regular word 42. Its two extra bytes count on the admitted path.
    src.write_text("pool { array a; push a 42; publish a; }")
    assert bound(call("target", src)) == 15
    code = (CONST + b"\x04" + GET + b"\0" + CONST + b"\x05\x4f" +
            GET + b"\x01" + CONST + b"\x02\x4f\x71\x6c")
    record = bytes([5, 10, 2, 0, 0, 0, 1, 4, 1, 1, 0xaa, 0x80, 0])
    wasm.write_bytes(kernel(code, arity=3, image=HEADER + record))
    fit(src, wasm, 17)
    replay(src, wasm, [(4, 2, 0), (5, 2, 0)], 17)
    call("target", src, CAP, 15, "--candidate", wasm)
    wasm.write_bytes(kernel(code, arity=3, image=HEADER + record[:-1]))
    call("target", src, CAP, 15, "--candidate", wasm, error="external-1 rejected")

    # Every input returns zero. Even a valid unused record is free.
    src.write_text(f"fn main() {{ tick {MAX}; tick 1; }}")
    wasm.write_bytes(kernel(ZERO, arity=3, image=data))
    fit(src, wasm, 0)
    assert bound(call("target", src, CAP, 0)) == 0
    replay(src, wasm, [(MAX, MAX, MAX)], 0)
    call("target", src, CAP, 0, CAP, 1, error="duplicate --receipt-bytes")
    call("target", src, CAP, -1, error="nonnegative decimal")
    call("target", "examples/words.lor", CAP, 1, "--word", "pairScore", error="requires a pool")


def examples(root):
    assert NODE and shutil.which("wasm2wat"), "the full replay requires Node and WABT"
    modules = samples = 0
    for src in sorted(Path("examples").rglob("*.lor")):
        points = boundaries(src)
        modes = [()]
        if re.search(r"\bpool\s+steps\b", src.read_text()):
            modes.append(("--from-header",))
        for flags in modes:
            wasm = root / f"example-{modules}.wasm"
            report = call("compile", src, wasm, *flags)
            floor = int(re.search(r"cells>=(\d+)", report).group(1)) if flags else 0
            cases = sorted(set(points + [(MAX, floor, MAX), (MAX, max(0, floor-1), MAX)]))
            replay(src, wasm, cases, bound(report), floor)
            modules += 1
            samples += len(cases)
    print(f"Observed every reported receipt ceiling across {modules} modules and {samples} calls")


if __name__ == "__main__":
    with TemporaryDirectory() as temp:
        root = Path(temp)
        scale(root)
        regions(root)
        submitted(root)
        if "--all" in sys.argv:
            examples(root)
    print("Checked host receipt byte caps for generated and submitted WebAssembly")
