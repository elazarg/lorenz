"""Compare certified scans with equivalent ordinary scans and checked lookups."""
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "tests"))
from plugin_meter import Module
from source import ROOT, invoke

EX = ROOT / "examples/plugins"
SWAP = ("--replace", ROOT / "lib/merge.lorlib", HERE / "merge-priced.lorlib")
PROGRAMS = [
    ("Merge", EX / "merge.lor", ()),
    ("Per-reader merge", EX / "merge.lor", SWAP),
    ("Probe heads", HERE / "merge-probe.lor", ()),
    ("Cache heads", HERE / "merge-cached.lor", ()),
    ("Interleave", EX / "interleave.lor", ()),
    ("Per-pair interleave", EX / "interleave-lengths.lor", ()),
    ("Probe partner", HERE / "interleave-probe.lor", ()),
]


def compare(folder):
    modules = []
    for i, (label, source, options) in enumerate(PROGRAMS):
        binary = folder / f"{i}.wasm"
        invoke("compile", source, binary, "--pages", 1, *options)
        modules.append((label, source, options, binary, Module(binary.read_bytes())))

    left, right = list(range(1, 8192, 2)), list(range(0, 8192, 2))
    for xs, ys in [(left, right), ([4095], right), (left, [4096])]:
        a, b = len(xs), len(ys)
        print(f"\n## Reader lengths {a:,} and {b:,}\n")
        print("| Program | Steps | Cells | Bytes | Guest cap | Guest ops | Loads | Stores |")
        print("| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |")
        for label, source, options, binary, module in modules:
            quote = json.loads(invoke("certify", source, binary, "--pages", 1, *options,
                                      "--lengths", f"{a},{b}", "--quote-json"))
            src, guest = quote["source"], quote["guest"]
            result = module.run([xs, ys], [a, src["steps"], src["cells"], 1, 1, b], limit=guest["ops"])
            if source.stem.startswith("merge"):
                expected = sorted(xs + ys)
            else:
                expected = [x for pair in zip(xs, ys) for x in pair]
            assert (result.status, result.sent) == (4, expected), (label, a, b)
            values = (src["steps"], src["cells"], guest["bytes"], guest["ops"],
                      result.ops, result.loads, result.stores)
            print(f"| {label} | " + " | ".join(f"{x:,}" for x in values) + " |")


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        compare(Path(tmp))
