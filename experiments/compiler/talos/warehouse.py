"""Independent instruction traces on the two actual warehouse modules."""
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from run import Case, build, check_access, instrument, replay, talos
from booking import CLIENT, REPLACE, check_denied, denials, grant
from embedded import image


def requests():
    # Ranges carry even the largest i32 length without allocating data.
    # No content is passed to either interpreter on a denial.
    for gate, (n, steps, cells, frames, calls, m, level) in denials():
        yield Case(gate, [range(n), range(m)], [steps, cells, frames, calls, level], 0), [[], []]
    # Reach the body, including a late invalid field after an early emit.
    for bins, holds, expected in [
            ([], [], []), ([7, 1, 0, 0, 1, 0], [], None),
            ([17, 7, 3, 18, 5, 2], [18], [17, 6])]:
        readers = [bins, holds]
        for calls, ack in [(0, True), (1, False), (1, True)]:
            status = 1 if expected is None else 2 if not calls else 4 if ack else 3
            args = [*grant(len(bins), len(holds)), calls, 10]
            yield Case("body", readers, args, status, expected if status >= 3 else None), readers


def compare(folder, name, flags):
    module = build(folder, CLIENT, flags)
    meter = module.meter
    assert module.file.read_bytes() == image("BookingBytes", name + "Bytes")
    check_denied(module.file, meter, flags)
    wat = module.file.with_suffix(".wat")
    subprocess.run(["wasm2wat", "--no-debug-names", module.file, "-o", wat], check=True)
    code = instrument(wat.read_text())
    cases = list(requests())
    seen = {}
    for (s, mem), obs in zip(cases, talos(wat, cases, meter, []), strict=True):
        assert replay(code, mem, s.params, s.ack, meter) == obs, (name, s)
        assert obs.result == meter.run(mem, s.params, s.ack, limit=module.bill["ops"])
        assert (obs.result.status, obs.result.sent) == (s.status, s.sent)
        assert obs.attempts == s.attempts
        check_access(CLIENT, s, meter, obs, False)
        if not s.status:
            r = obs.result
            size = (r.ops, r.stack, r.control)
            assert size == seen.setdefault(s.name, size)
    print(name, len(cases), "calls agreed", seen)
    return seen


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        old = compare(Path(folder), "fused", ())
        new = compare(Path(folder), "separate", REPLACE)
        assert old == new
