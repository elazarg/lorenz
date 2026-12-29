"""Exercise the packet builder and make sure predictable scoring errors are caught."""

from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

TRIAL = Path(__file__).resolve().parents[1]


def run(*args, reject=None):
    r = subprocess.run([sys.executable, "-B", TRIAL / "score/replay.py", *args],
                       capture_output=True, text=True, timeout=30)
    if reject is None:
        assert r.returncode == 0, (r.stdout, r.stderr)
    else:
        assert r.returncode == 1 and reject in r.stderr, (reject, r.stderr)


def packet(folder):
    run("--public", folder)
    original = {p.name: p.read_bytes() for p in folder.iterdir()}
    expected = {"Brief.md", "Interface.txt", "Pool.md", "Portable.md", "Postconditions.md",
                "Prices.md", "Quotas.md", "Resumption.md"}
    assert original.keys() == expected
    for data in original.values():
        text = data.decode()
        for link in re.findall(r"\]\(([^)]+)\)", text):
            path = link.partition("#")[0]
            assert not path or path in expected, link
        assert "97,11,29,31,13,3,5" not in text and "steps 109 cells 30" not in text
        assert "Reference calibration" not in text and "design/a.lorlib" not in text
    run("--public", folder, reject="destination already exists")
    assert original == {p.name: p.read_bytes() for p in folder.iterdir()}


def scoring(folder):
    source = (TRIAL / "reference/client.lor").read_text()
    pred = (TRIAL / "reference/Prediction.md").read_text()

    def score(program, prediction, reason=None):
        (folder / "client.lor").write_text(program)
        (folder / "Prediction.md").write_text(prediction)
        run("--submission", folder, reject=reason)

    score(source.replace("supply", "available"), pred)
    for i, field in enumerate(["budget", "exits", "spent", "returned", "last", "complete"]):
        wrong = pred.splitlines()
        wrong[i] += " 0"
        score(source, "\n".join(wrong), "prediction of " + field)
    score(source, "\n".join(pred.splitlines()[:6]), "missing calculation")
    for old, new, why in [
        ("steps 109", "steps 99", "pool header"),
        ("Ticks = 2", "Ticks = 1", "pool header"),
        ('use "provider.lorlib";', 'use "provider.lorlib"; use "other.lorlib";', "single import"),
        ("push log 97;", "push log 97; // note", "client-only source"),
        ("11, 29", "29, 11", "cannot prove suffix="),
        # A larger delegation still pays for just two samples.
        ("ticks 3 as window", "ticks 4 as window", "event Ticks split 3"),
        ("energy 5 as supply", "energy 6 as supply", "spends="),
        ("push log energy.balance;", "push log ticks.balance;", "cannot prove suffix="),
        ("merge supply into energy;", "merge supply into ticks;", "quota"),
        ("drop log;", "", "client.lor:"),
    ]:
        assert source.count(old) == 1
        score(source.replace(old, new), pred, why)


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        packet(Path(tmp) / "packet")
        scoring(Path(tmp))
    print("Public packet checked. Accepted a renaming and rejected 17 altered submissions.")
