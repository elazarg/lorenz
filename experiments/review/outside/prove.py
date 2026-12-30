"""Run the fixed-limit checker on the test binaries. No supplied hints."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

from build import CASES, HERE, digest

ROOT = HERE.parents[2]
TOOL = ROOT / "experiments/compiler/ceilings"
sys.path.insert(0, str(TOOL))
from check import Refusal, build, check  # noqa: E402


def quote(raw, limit):
    try:
        answer, _ = check(raw, limit)
        return answer["instructions"]
    except subprocess.TimeoutExpired:
        return "timeout"
    except Refusal as exc:
        line = str(exc).splitlines()[0]
        if line.startswith("proposal failed "):
            return json.loads(line.removeprefix("proposal failed "))["failure"]
        return line
    except (subprocess.SubprocessError, OSError, ValueError, KeyError, TypeError, RecursionError) as exc:
        return type(exc).__name__


def controls(development):
    source = (ROOT / "Proofs/CeilingExamples.lean").read_text()
    literal = source.split("def image : ByteArray := ⟨#[", 1)[1].split("]⟩", 1)[0]
    original = quote(bytes(int(x) for x in literal.split(",")), 4096)
    path = development / "dev4.wasm"
    if digest(path) != "fc522ccc502350d102332f45aa6f34b44526d3fc5a941dc6cc9423e9cecb6e6e":
        raise ValueError("wrong control")
    positive = quote(path.read_bytes(), 4096)
    bad = subprocess.check_output(["wat2wasm", HERE / "refuse.wat", "--output=-"])
    negative = quote(bad, 4096)
    if original != 126990 or positive != 73738 or isinstance(negative, int):
        raise ValueError("unexpected controls")
    print("controls", original, positive, negative, file=sys.stderr)


def score(images):
    seen = set()
    paths = [(s, images / f"{s}.wasm") for s in CASES if (images / f"{s}.wasm").exists()]
    reading = subprocess.check_output(
        ["lake", "env", "lean", "--run", TOOL / "ReadEntries.lean",
         *(p.resolve() for _, p in paths)], cwd=ROOT, text=True)
    reasons = dict(zip((s for s, _ in paths), reading.splitlines(), strict=True))
    for name in CASES:
        if name not in reasons:
            yield {"name": name, "failure": "build"}
            continue
        path = images / f"{name}.wasm"
        sha = digest(path)
        if sha in seen:
            raise ValueError("duplicate images cannot count as independent cases")
        seen.add(sha)
        raw = path.read_bytes()
        result = {4096: quote(raw, 4096)}
        if isinstance(result[4096], int):
            if reasons[name] != "accepted":
                raise ValueError("reader disagrees with certificate")
            for n in (64, 128, 256, 512, 1024, 2048):
                result[n] = quote(raw, n)
        yield {"name": name, "sha256": sha, "bytes": len(raw),
               "reader": reasons[name], "limits": result}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("development", type=Path)
    parser.add_argument("images", type=Path, nargs="?")
    args = parser.parse_args()
    build()
    controls(args.development)
    if args.images is not None:
        for row in score(args.images):
            print(json.dumps(row, separators=(",", ":")), flush=True)
