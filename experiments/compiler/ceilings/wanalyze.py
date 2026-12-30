"""Run a pinned Wanalyze on copies of the unchanged comparison binaries."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess


HERE = Path(__file__).resolve().parent
STUDY = HERE.parents[1] / "review/ceilings/primary.jsonl"
BUBBLE = "9ef9bea5a4b89ad73e116cbb0bff88617130525a7bfbd3e7b7b013789979f053"
REFERENCE = "9645a143c40138a4de793a58484ef78fa97b9b02c66efdcee50d4173c71fa318"


def checked(path, expected):
    data = path.read_bytes()
    if sha256(data).hexdigest() != expected:
        raise ValueError(f"wrong image for {path.name}")
    return data


def run(exe, folder, raw, export):
    folder.mkdir()
    path = folder / "guest.wasm"
    path.write_bytes(raw)
    obj = subprocess.check_output(["wasm-objdump", "-x", path], text=True)
    index, = re.findall(r' - func\[(\d+)\].* -> "' + re.escape(export) + '"', obj)
    target = folder / f"guest-funcs/guest-func{index}.costs"
    with (folder / "log").open("w") as log:
        try:
            proc = subprocess.run([exe, path.name], cwd=folder, timeout=60,
                                  stdout=log, stderr=subprocess.STDOUT)
        except subprocess.TimeoutExpired:
            return "timeout"
    if proc.returncode:
        return f"exit {proc.returncode}"
    if not target.exists():
        return "no output"
    text = target.read_text()
    if not text.startswith(f"|f{index}| = "):
        raise ValueError("wrong function")
    if export == "bubble":
        checked(target, REFERENCE)
        return "matched upstream cost file"
    return dict(function=int(index), bytes=target.stat().st_size,
                infinity=len(re.findall(r"\bInf(?:inity)?\b", text)),
                iterations=text.count("N("))


def compare(exe, control, modules, out):
    out.mkdir()
    status = run(exe, out / "bubble", checked(control, BUBBLE), "bubble")
    print("bubble", status, flush=True)
    if status != "matched upstream cost file":
        raise SystemExit("check the pinned build before comparing")
    done = {}
    for case in map(json.loads, STUDY.read_text().splitlines()):
        name, digest = case["id"], case["sha256"]
        raw = checked(modules / f"{name}.wasm", digest)
        if digest in done:
            print(name, "same bytes as", done[digest], flush=True)
            continue
        done[digest] = name
        print(name, run(exe, out / name, raw, "run"), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("exe", type=Path)
    parser.add_argument("bubble", type=Path)
    parser.add_argument("modules", type=Path)
    parser.add_argument("new_directory", type=Path)
    args = parser.parse_args()
    compare(args.exe.resolve(), args.bubble, args.modules, args.new_directory.resolve())
