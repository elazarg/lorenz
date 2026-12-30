"""Post-trial analysis. Compare unchanged supplier contracts with inferred ones."""
from pathlib import Path
import re
from subprocess import run
import sys
from tempfile import TemporaryDirectory


def call(*args, failure=""):
    proc = run([sys.argv[1], *args], capture_output=True, text=True, timeout=20)
    if proc.returncode == 1 and failure and failure in proc.stderr:
        return None
    if proc.returncode:
        raise AssertionError(proc.stderr)
    return proc.stdout


def exchange(design, provider, same=False):
    client, original = design / "client.lor", design / "bins.lorlib"
    if same:
        return call("relink", client, original, provider, "--same",
                    failure="cannot prove matching offers") is not None
    status = call("relink", client, original, provider, failure="pass price unproved")
    if status is None:
        return False
    assert "identical admission gates" in status
    call("target", client, "--replace", original, provider, "--pages", "1")
    return True


def check(tmp):
    root = Path(__file__).resolve().parent
    pairs = [root / "attempts" / str(i) for i in range(1, 9)]
    variants = {}
    for i, folder in enumerate(pairs, start=1):
        original = folder / "supply" / "swap.lorlib"
        inferred = tmp / f"provider{i}.lorlib"
        text, changes = re.subn(r"budget steps [^{]+(?=\{)", "budget infer ", original.read_text())
        assert changes == 1
        inferred.write_text(text)
        call("check", inferred, "--against", original)
        variants[i] = original, inferred
        result = call("interface", inferred).strip().splitlines()[-1].strip()
        same = exchange(folder / "design", original, same=True)
        print(i, "same" if same else "unknown", result)
    for index, mode in enumerate(["submitted", "inferred"]):
        print(mode, "contract, columns are suppliers")
        total = 0
        for i, folder in enumerate(pairs, start=1):
            rows = []
            for design in [folder / "design", folder / "design" / "first"]:
                rows.append([exchange(design, path[index]) for path in variants.values()])
            assert rows[0][i-1]
            total += sum(rows[0])
            print(i, *("Y" if x else "." for x in rows[0]), sum(rows[0]), "first", sum(rows[1]))
        print(total, "of 64 admitted")


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        check(Path(tmp))
