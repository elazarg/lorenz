"""Compare a client that pins the old width with length-sensitive inference."""
from argparse import ArgumentParser
import json
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
APP = ROOT / "examples/plugins/topk.lor"
PIN = "plugin selectTop upto 4096"


def ask(cli, *args):
    return run([cli, *map(str, args)], capture_output=True, text=True, check=True).stdout.strip()


def measure(cli, src, wasm):
    ask(cli, "compile", src, wasm, "--ops", 10_000_000, "--pages", 1)

    def quote(n):
        q = json.loads(ask(cli, "certify", src, wasm, "--lengths", n, "--quote-json"))
        assert q["lengths"] == [n]
        return q["source"]["steps"], q["source"]["cells"], q["guest"]["ops"]
    return quote


def main(folder, cli, previous):
    old, new = folder / "pinned.wasm", folder / "sized.wasm"
    src = folder / "pinned.lor"
    assert APP.read_text().count(PIN) == 1
    (folder / "topk.lorlib").write_bytes((ROOT / "lib/topk.lorlib").read_bytes())
    client = APP.read_text().replace("../../lib/topk.lorlib", "topk.lorlib")
    src.write_text(client.replace(PIN, PIN + " budget steps 240*n + 2655 width 512"))
    pinned = measure(cli, src, old)
    sized = measure(cli, APP, new)
    if previous:
        measure(previous, APP, folder / "previous.wasm")
        assert old.read_bytes() == (folder / "previous.wasm").read_bytes()
    print("Pinned bytes", old.stat().st_size, "inferred bytes", new.stat().st_size)
    print("n | pinned steps cells ops | inferred steps cells ops")
    for n in (0, 1, 4, 8, 64, 256, 511, 512, 513, 4096):
        before, after = pinned(n), sized(n)
        print(n, "|", *before, "|", *after)
        assert before[:2] == (240*n + 2_894_444, n + 1024)
        m = min(n, 512)
        assert after[:2] == (240*n + m*(11*m+16) + 2668, n + 2*m)
        if n < 512:
            assert all(x < y for x, y in zip(after, before))
        else:
            assert before[:2] == after[:2]

    for steps, cells in [pinned(4)[:2], sized(4)[:2]]:
        for path, wasm in ((src, old), (APP, new)):
            trace = ask(cli, "trace", path, "--wasm", wasm, "0,4294967295,2,2", steps, cells, 1, 1, 3)
            print(path.stem, steps, cells, trace.replace("\n", " "))
            if path == src and steps < pinned(4)[0]:
                assert "status=0 sent=none spent=0" in trace
            else:
                assert "status=4 sent=[4294967295,2,2] spent=1" in trace
                assert "work=1638 cells=10" in trace


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--lorenz", type=Path, default=ROOT / ".lake/build/bin/lorenz")
    parser.add_argument("--previous", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        main(Path(tmp), args.lorenz, args.previous)
