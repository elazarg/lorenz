#!/usr/bin/env python3
"""Compare padded top-k plugins with Python sorting and the existing loan price."""

from functools import cache
from itertools import product
import json
import os
from pathlib import Path
from random import Random
import re
import struct
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
LORENZ = os.environ.get("LORENZ", ROOT / ".lake/build/bin/lorenz")
MAX = 2**32 - 1


def cli(*args, error=None):
    result = subprocess.run([LORENZ, *map(str, args)], capture_output=True, text=True, timeout=15)
    if error is not None:
        assert result.returncode and error in result.stderr + result.stdout, result
    elif result.returncode:
        raise RuntimeError(result.stderr + result.stdout)
    return result.stdout


def samples():
    rng = Random(20261230)
    yield [rng.getrandbits(32) for _ in range(4096)], 512
    yield [MAX] * 4096, 512
    yield [MAX] * 511 + [1] * 3585, 512
    yield [rng.randrange(19) for _ in range(4096)], 512
    yield list(range(4096)), 512
    yield list(reversed(range(4096))), 8
    yield [0, MAX, MAX, 2**31], 512


def trace(source, wasm, temp, inputs, args, expected, ops):
    cmd = ["trace", source, "--wasm", wasm]
    for i, words in enumerate(inputs):
        path = temp / f"reader{i}.u32le"
        path.write_bytes(struct.pack(f"<{len(words)}I", *words))
        cmd += ["--reader-u32le" if i else "--u32le", path]
    text = cli(*cmd, *args, *(["--refuse"] if expected["status"] == 3 else []))
    payload = json.dumps(expected["sent"], separators=(",", ":")) if expected["spent"] else "none"
    assert (f'status={expected["status"]} sent={payload} spent={expected["spent"]} '
            f'remaining={expected["remaining"]}') in text, text
    work, cells, frames, actual = map(int, re.search(
        r"work=(\d+) cells=(\d+) frames=(\d+)\s+ops=(\d+)", text).groups())
    assert work <= args[0] and cells <= args[1] and frames <= args[2] and actual <= ops, text
    if expected["status"] == 0:
        assert (work, cells, frames) == (0, 0, 0), text
    return work, actual


def check(name, temp):
    source, wasm = HERE / f"{name}.lor", temp / f"{name}.wasm"
    word = name in ("direct", "topk")
    caps = ("--ops", 10_000_000) if name == "topk" else ()
    cli("compile", source, wasm, "--pages", 1, *caps)

    @cache
    def quote(n, k):
        lengths = [n] if word else [k, n]
        q = json.loads(cli("certify", source, wasm, "--lengths", ",".join(map(str, lengths)),
                           "--pages", 1, *caps, "--quote-json"))
        assert q["schema"] == "lorenz.plugin.v1" and q["lengths"] == lengths
        s, g = q["source"], q["guest"]
        assert g["pages"] == 1 and g["bytes"] == wasm.stat().st_size
        assert s["frames"] == s["calls"] == 1
        extra = {"direct": 512, "topk": 1024}.get(name, 2 * k)
        assert s["cells"] == n + extra
        if name == "topk":
            assert s["steps"] <= 4_000_000 and s["cells"] <= 5120 and g["ops"] < 79_712_833
        return s, g

    for k in (8, 64, 512):
        s, g = quote(4096, k)
        print(f'{name:7} {k:3} {s["steps"]:10} {s["cells"]:5} {g["ops"]:10} {g["pages"]:5} {g["bytes"]:5}')

    cases = []
    traces = 0

    def add(data, k, status=4, short=None, meter=False):
        nonlocal traces
        s, g = quote(len(data), 512 if word else k)
        grant = [s["steps"], s["cells"], s["frames"], s["calls"]]
        if short is not None:
            grant[short] -= 1
        inputs = [data] if word else [[0] * k, data]
        args = grant + ([k] if word else [])
        sent = sorted(data + [0] * k, reverse=True)[:k] if status >= 3 else None
        spent = int(status >= 3)
        expected = dict(status=status, sent=sent, spent=spent, remaining=grant[3] - spent)
        cases.append([inputs[0] if word else inputs, args, expected])
        if meter:
            traces += 1
            return trace(source, wasm, temp, inputs, args, expected, g["ops"])

    for data in ([], [0], [MAX, 0, MAX], [8, 2, 8, 4, 12, 3, 1, 8], [9]*10, [0, 2**31, MAX, 1]):
        for k in (0, 1, 2, 4, 8):
            add(data, k, meter=True)
    for n in range(5):
        for data in product((0, 1, MAX), repeat=n):
            for k in range(6):
                add(list(data), k)
    for i, (data, k) in enumerate(samples()):
        if name == "topk" and i == 0:
            work, ops = add(data, k, meter=True)
            print(f"  full random trace   source {work}   guest {ops}")
        else:
            add(data, k)
    if word:
        for k in (513, MAX):
            add([MAX], k, status=1, meter=True)
        for slot in range(4):
            add([MAX], 1, status=2 if slot == 3 else 0, short=slot, meter=True)
        add([MAX], 513, status=0, short=0, meter=True)
        add([MAX], 1, status=3, meter=True)
        for extra, error in (([], "expected 1 word"), ([-1], "decimal word"), ([MAX+1], "32 bits")):
            cli("trace", source, "0", 4_000_000, 5120, 1, 1, *extra, error=error)

    subprocess.run(["node", HERE / "engine.mjs", wasm, name], input=json.dumps(cases),
                   text=True, check=True, timeout=15)
    print(f"  {len(cases)} engine cases, {traces} source traces")


def loan():
    heap = ROOT / "lib/heap.lorlib"
    for k in (8, 64, 512):
        text = cli("growth", heap, "largest", "--fixed", "dst", k, "--at", 4096)
        public, linked = map(int, re.findall(r"steps<=.*?value=(\d+)", text))
        assert f"steps={public}" in cli("price", heap, "largest", 4096)
        print(f"largest {k:3} public {public}   expanded {linked}   loan only")


if __name__ == "__main__":
    print("n=4096    k      steps cells  guest ops pages bytes")
    with TemporaryDirectory() as directory:
        for program in ("rank", "rescan", "direct", "topk"):
            check(program, Path(directory))
    loan()
