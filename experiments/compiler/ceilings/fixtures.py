"""Check the entry convention of the pinned function-runner build fixtures."""
import argparse
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re
import subprocess


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
# All 18 tests/fixtures/build/*.wasm at 0ac9485c18f2691844a6e5d76835a513d6f99fc5
DIGEST = "fb0e85d04fd0e7090f7cf9f4baaaf2dcf82472c8c60e0c250bc508c7dabbfd62"


def output(*args):
    return subprocess.check_output(args, cwd=ROOT, text=True)


def signatures(path):
    """WABT prints the export, function and signature tables separately."""
    output("wasm-validate", path)
    dump = output("wasm-objdump", "-x", path)
    types = dict(re.findall(r" - type\[(\d+)\] (.*)", dump))
    funcs = dict(re.findall(r" - func\[(\d+)\] sig=(\d+)", dump))
    exports = re.findall(r' - func\[(\d+)\].* -> "(.*)"', dump)
    if len(exports) != sum(' -> "' in s and ' - func[' in s for s in dump.splitlines()):
        raise ValueError(f"unexpected WABT export syntax for {path.name}")
    return [(name, types[funcs[i]]) for i, name in exports]


def check(folder):
    files = sorted(folder.resolve().glob("*.wasm"))
    digest = sha256()
    for f in files:
        digest.update(f.name.encode() + b"\0" + sha256(f.read_bytes()).digest())
    if digest.hexdigest() != DIGEST:
        raise ValueError("supply the pinned tests/fixtures/build directory")
    exports = list(map(signatures, files))
    subprocess.run(["lake", "build", "Lorenz.Wasm.Ceiling.Decode"], cwd=ROOT, check=True)
    readings = output("lake", "env", "lean", "--run", HERE / "ReadEntries.lean", *files)
    refusals = Counter()
    for path, functions, result in zip(files, exports, readings.splitlines(), strict=True):
        print(path.name, ", ".join(n + " " + t for n, t in functions) or "—", "|", result)
        reason = re.sub(r"^invalid Lorenz WebAssembly at byte \d+: ", "", result)
        refusals[reason] += 1
    print(len(files), "modules,", sum(map(bool, exports)), "with function exports")
    print(Counter(t for functions in exports for _, t in functions))
    print(refusals)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    check(parser.parse_args().folder)
