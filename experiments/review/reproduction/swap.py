"""Replay the two independently written readers under one client contract."""

from pathlib import Path
from subprocess import run
from sys import argv
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
CLIENT = """use "feed2.lorlib";
plugin feed upto 32768 budget steps 70*rows(n,4) + 12 width rows(n,4) publish with quota(Calls);
"""


def check(compiler, dest):
    client = dest / "fixed.lor"
    client.write_text(CLIENT)
    before, after = (dest / f"feed{i}.lorlib" for i in (2, 1))
    for lib in (before, after):
        src = HERE / "attempts" / lib.stem / "first.lor"
        body, sep, app = src.read_text().partition("\nplugin ")
        assert sep and app.strip() == "feed upto 32768 publish with quota(Calls);"
        lib.write_text("export feed;\n\n" + body)
        run([compiler, "target", src, "--byte-input", "--pages", "1"], check=True)
    run([compiler, "relink", client, before, after, "--same"], check=True)
    for lib, flags in ((before, []), (after, ["--replace", before, after, "--same"])):
        wasm = lib.with_suffix(".wasm")
        for cmd in ("compile", "certify"):
            run([compiler, cmd, client, wasm, "--byte-input", "--pages", "1", *flags], check=True)


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        check(argv[1] if len(argv) > 1 else "lorenz", Path(folder))
