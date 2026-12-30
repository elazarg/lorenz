"""Build the ten outside subjects in a new directory from pinned files."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from urllib.request import urlopen


HERE = Path(__file__).resolve().parent
SOURCES = json.loads((HERE / "sources.json").read_text())
# Directory containing headers and optional separate translation unit.
CASES = {
    "adler": ("zlib", "adler32.c"),
    "crc": ("zlib", "crc32.c"),
    "length": ("utf8", None),
    "valid": ("utf8", None),
    "request": ("pico", "picohttpparser.c"),
    "response": ("pico", "picohttpparser.c"),
    "json_array": ("jsmn", None),
    "compress": ("lz4", "lz4.c"),
    "find": (None, None),
    "bounded": (None, None),
}


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def check_files(root, runtime, src, download):
    pins = {
        root / "lib/wasm32-wasi/libc.a":
            "7098f71425f94d61d4d9f7297da8ae8d557a7d80a4767b3e3bbe9d05bfe5a67a",
        root / "lib/wasm32-wasi/crt1-reactor.o":
            "f79e2e16b0eb8c4dd230536a9d98d3d79ba6415bc16f838ca545146e8e63ac57",
        runtime: "e80ff19ac459d897bf2c7bf9e0ae556ec0f944ac250617fcf32b781b9fbc4d08",
    }
    if download:
        src.mkdir()
    for name, pin in SOURCES.items():
        path = src / name
        if download:
            path.parent.mkdir(exist_ok=True)
            with urlopen(pin["url"], timeout=60) as reply, path.open("xb") as f:
                f.write(reply.read(1 << 20))
        pins[path] = pin["sha256"]
    for path, expected in pins.items():
        if digest(path) != expected:
            raise ValueError(f"wrong content for {path.name}")


def build(root, runtime, src, out, development):
    flags = ["clang", "--target=wasm32-wasi", f"--sysroot={root}", "-O2", "-flto",
             "-std=gnu11", "-mexec-model=reactor", "-nodefaultlibs",
             "-Wl,--strip-all,--export-memory,--export=payload,--export=run"]
    out.mkdir()
    for name in (["dev1", "dev2", "dev3", "dev4"] if development else CASES):
        path = out / (name + ".wasm")
        if development:
            files = [f"-DDEV={name[-1]}", HERE / "development.c"]
        else:
            directory, source = CASES[name]
            files = [f"-DCASE_{name.upper()}", HERE / "adapter.c"]
            if directory:
                files += ["-I", src / directory]
            if source:
                files.append(src / directory / source)
            if name == "compress":
                files.append("-Wl,--export=output")
        cmd = [*flags, *files, "-lc", runtime, "-o", path]
        if subprocess.run(cmd).returncode:
            print(name, "build failed")
            continue
        subprocess.run(["wasm-validate", path], check=True)
        print(name, path.stat().st_size, digest(path), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path, help="WASI sysroot containing lib/wasm32-wasi")
    parser.add_argument("runtime", type=Path, help="compiler builtins archive")
    parser.add_argument("src", type=Path, help="pinned C source tree")
    parser.add_argument("out", type=Path, help="new images directory")
    parser.add_argument("--download", action="store_true", help="fetch the pinned sources into a new tree")
    parser.add_argument("--development", action="store_true", help="build only the four development loops")
    args = parser.parse_args()
    check_files(args.root, args.runtime, args.src, args.download)
    build(args.root, args.runtime, args.src, args.out, args.development)
