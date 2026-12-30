"""Prepare the pinned Talos execution slice in a fresh external directory."""
import argparse
from hashlib import sha256
from http.client import IncompleteRead
import os
from pathlib import Path
import subprocess
import time
from urllib.error import HTTPError, URLError
from urllib.request import urlopen

REV = "33d92eb2ce0c90786dfc58ee9e590e3c74079024"
URL = f"https://raw.githubusercontent.com/cajal-technologies/talos/{REV}/interpreter"
FILES = {
    "Mem": "635bf338c96a65c4cad734e9da968f8d173e6010f9f91f2a3f2f9c5447b3e80c",
    "IEEE754": "543a2dd8ec0cb51c5b5462bf208a748defdad2baafee3393025213e1238a3373",
    "Float": "d5baa7a3f6ad0ee0c10bc08a2e508e7d37a3d2c0d06cce90089511c242c8df66",
    "Simd": "92bfd6456f3f08e210316b59a8418792e20783379dfb93250c25d1a5e581d532",
    "Syntax": "842cffe1228fd909fd1ffbced1ac1e9805c6fdd23eaa18f8b90df602343d69bd",
    "Locals": "39d53bc5132690f501df366b593f559dd16d2817aa07c5b1995213e576414dbe",
    "Continuation": "bde23e3ed5d42ab0739e79ef7a301987c37115963e90a4cfa160aa1c2fccebcc",
    "Host": "c68cc479995d43f581198b9d0019dfda9984269592b0b685a28206950a054389",
    "Semantics": "bb13a7adcb6d10d03230b6bdd5b8f9cb974e7cd2a27d0ead6a5d79de04cb2b8b",
    "Decoder/Wat": "b7475cb99fd72dfcc0f67152550671e85ea5895ad37b7b6f9f032342e8b4e6d3",
    "SmallStep": "965ade15ea4f88a7878d8cb0d4282324208212d2d9321e0969c897e0b906a2c6",
}


def fetch(path):
    for attempt in range(3):
        try:
            with urlopen(f"{URL}/{path.as_posix()}", timeout=30) as response:
                return response.read()
        except (URLError, IncompleteRead, TimeoutError, ConnectionError) as error:
            if isinstance(error, HTTPError) and error.code < 500 and error.code not in (408, 429):
                raise
            if attempt == 2:
                raise
            time.sleep(2**attempt)


def extract(name, source):
    path = Path("Interpreter/Wasm", name + ".lean")
    if source:
        data = (source / path).read_bytes()
    else:
        data = fetch(path)
    if sha256(data).hexdigest() != FILES[name]:
        raise ValueError(f"unexpected Talos source for {path}")
    lines = data.splitlines(keepends=True)
    if name == "Semantics":  # Omit the legacy big-step evaluator and initializers.
        lines = lines[:464] + lines[2459:2460]
    if name == "SmallStep":  # Keep transitions, initialization and runSteps.
        lines = lines[:3262] + lines[7619:7704] + lines[8079:8081]
    return path, b"".join(lines)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--source", type=Path, help="offline Talos interpreter/ tree")
    options = parser.parse_args()
    lean = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip()) / "bin/lean"
    options.directory.mkdir()
    for name in FILES:
        path, data = extract(name, options.source)
        dest = options.directory / path
        dest.parent.mkdir(exist_ok=True, parents=True)
        dest.write_bytes(data)
        subprocess.run([lean, "-j1", "-o", path.with_suffix(".olean"), path], check=True,
                       cwd=options.directory, env=dict(os.environ, LEAN_PATH="."))
