"""Compare trace cost as one field grows, holding the number of slots fixed.

Use --previous with a build of 1470000. CPU times include process startup.
Host measurements are separate from the certified guest operation counts.
"""

import argparse
from pathlib import Path
import re
import resource
import subprocess
from tempfile import TemporaryDirectory


def cpu():
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    return usage.ru_utime + usage.ru_stime


def timed(checker, mode, path, n, flags=()):
    before = cpu()
    data = subprocess.check_output([checker, mode, "examples/plugins/csv-column.lor", *flags,
                                    "--bytes", path, str(77*n+63), str(2*n+1), "1", "1", "1", "0"],
                                   text=True, timeout=90)
    return data.strip(), cpu() - before


def compare(checkers, path):
    # Keep the archived trace's instruction stream fixed across compilers.
    wasm = path.with_suffix(".wasm")
    subprocess.check_output([checkers["current"], "compile", "examples/plugins/csv-column.lor",
                             wasm, "--baseline"])
    print("words  guest_ops  " + "  ".join(f"{key}_cpu_s" for key in checkers))
    for n in [512, 1024, 2048, 4096, 8191]:
        path.write_bytes(b"x" * n)
        runs = [timed(c, "trace", path, n, ("--wasm", wasm) if name == "current" else ())
                for name, c in checkers.items()]
        traces = {text for text, _ in runs}
        assert len(traces) == 1, n
        trace = traces.pop()
        first, usage, machine = trace.splitlines()
        assert first.startswith("accepted status=4 ")
        assert first == timed(checkers["current"], "run", path, n)[0]
        assert usage == f"work={49*n+63} cells={2*n+1} frames=1"
        ops = int(re.search(r"ops=(\d+)", machine)[1])
        assert ops == 78*n + 104
        print(f"{n:5}  {ops:9}" + "".join(f"  {seconds:12.4f}" for _, seconds in runs))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--current", default=".lake/build/bin/lorenz")
    parser.add_argument("--previous")
    options = parser.parse_args()
    builds = {"previous": options.previous} if options.previous else {}
    builds["current"] = options.current
    with TemporaryDirectory() as folder:
        compare(builds, Path(folder, "input.csv"))
