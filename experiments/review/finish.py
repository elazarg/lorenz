"""Compare measured execution at 256 bytes with admission bounds at 8192 bytes.

Run python3 experiments/review/finish.py [lorenz]. Each workload contains 16
equal-length records. Vary how many match, including none and all.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
import csv
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "tests"))
from plugin_records import CSV, LIMIT, batch, bursts, check_sent, paths, price
from plugins import EX, invoke, report


def measure(oracle, args, source):
    with TemporaryDirectory() as folder:
        wasm = Path(folder) / "baseline.wasm"
        bill = report(invoke("compile", source, wasm, "--baseline"))
        yield from measurements(oracle, args, source, wasm, bill)


def measurements(oracle, args, source, wasm, bill):
    steps, cells, _ = price(source, LIMIT)
    grant = price(source, 256)
    for kept in (0, 1, 8, 16):
        data = batch(oracle, (i < kept for i in range(16)))
        output = oracle(data, *args)
        assert len(data) == 256 and len(output) == 16 * kept
        wire = ",".join(map(str, data))
        trace = invoke("trace", source, "--wasm", wasm, wire, *grant, 1, *args)
        check_sent(trace, dict(status=4, sent=list(output), spent=1, remaining=0))
        work, peak = re.search(r"work=(\d+) cells=(\d+)", trace).groups()
        yield (source.stem, kept, work, peak, report(trace)["ops"],
               steps, cells, bill["ops"], bill["pages"])


if __name__ == "__main__":
    rows = csv.writer(sys.stdout, lineterminator="\n")
    rows.writerow(("source", "kept", "work_256", "peak_cells_256", "ops_256",
                   "max_steps_8192", "max_cells_8192", "max_ops_8192", "pages"))
    for oracle, args in [(paths, (CSV,)), (bursts, (128, 17))]:
        rows.writerows(measure(oracle, args, HERE / f"{oracle.__name__}-rescan.lor"))
        rows.writerows(measure(oracle, args, EX / f"{oracle.__name__}.lor"))
