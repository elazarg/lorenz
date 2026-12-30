"""Check the published results, optionally rebuilding both rounds in a pinned tree."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PILOT = Path("experiments/review/suppliers")
SEATS = range(1, 9)
WORK = ["sample", "one", "alternating", "grouped", "cycling", "distinct"]


def manifest(name, folder):
    for line in (HERE / name).read_text().splitlines():
        digest, path = line.split("  ", 1)
        assert sha256((folder / path).read_bytes()).hexdigest() == digest, path


def screened(record):
    return record.get("samples") == 969 and record.get("denials") == 1541


def results(round_name):
    records = [json.loads(line) for line in (HERE / f"{round_name}.jsonl").read_text().splitlines()]
    assert len(records) == len(SEATS)
    for row in records:
        assert screened(row["c"]) and screened(row["self"])
        assert row["standalone"]["over"]["guest"] == 0
        assert all(row["standalone"]["over"][k] == 0 for k in ("cells", "frames", "calls"))
        for stage in ("c", "self"):
            assert list(row[stage]["usage"]) == WORK
            for name, (used, reserved) in row[stage]["usage"].items():
                limit = 3776 if name == "sample" else 12714496
                assert 0 < used <= reserved <= limit
                if stage == "c":
                    assert reserved == limit
        if screened(row["installed"]):
            assert row["fit"] is True and row["offers"] == [True, True]
            assert row["installedCosts"]["first"] is None
        else:
            expect = "cannot prove matching" if row["fit"] is True else "pass price unproved"
            assert row["installed"]["failure"] == expect
    return records


def summary(records):
    return (sum(r["fit"] is True for r in records),
            sum(r["offers"][0] for r in records), sum(r["offers"][1] for r in records),
            [i for i, r in enumerate(records, 1) if screened(r["installed"])])


def replay(root, first, final):
    import os
    trial = root / PILOT
    manifest("TASK.sha256", trial)
    assert sha256((trial / "../batch/budget.mjs").read_bytes()).hexdigest() == (
        "98edc1d7cb4328a57ad168bbb954004d2c282ee01289b1c065d4019530c080f6")
    checker = Path(os.environ.get("LORENZ", root / ".lake/build/bin/lorenz")).resolve()
    env = dict(os.environ, LORENZ=str(checker))
    subprocess.run(["node", "controls.mjs"], cwd=trial, env=env, check=True)
    for directory, expected in [("first", first), ("", final)]:
        paths = [HERE / "attempts" / str(i) / directory for i in SEATS]
        raw = subprocess.check_output(["node", "score.mjs", *paths], cwd=trial, env=env, text=True)
        for i, line, row in zip(SEATS, raw.splitlines(), expected, strict=True):
            current = json.loads(line)
            assert current == row, (i, directory, current, row)

    # After the fixed trial, compare the two installed binaries with the reference.
    client = root / "examples/plugins/allowance-rows.lor"
    with TemporaryDirectory() as tmp:
        def build(seat, *flags):
            out = Path(tmp) / f"{seat}.wasm"
            subprocess.run([checker, "compile", client, out, *flags, "--pages", "1"],
                           cwd=root, stdout=subprocess.DEVNULL, check=True)
            return out.read_bytes()

        reference = build(0)
        for i in summary(final)[3]:
            library = HERE / "attempts" / str(i) / "supplier.lorlib"
            assert build(i, "--replace", client.with_suffix(".lorlib"), library,
                         "--fit", "--same") == reference
        print("Both rounds, controls and installed byte comparisons reproduced.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", type=Path, help="built checkout of the commit in PIN.md")
    args = parser.parse_args()
    manifest("SUBMISSIONS.sha256", HERE)
    manifest("TASK.sha256", HERE)
    first, final = results("first"), results("final")
    assert summary(first) == (3, 0, 6, [])
    assert summary(final) == (8, 2, 5, [1, 2])
    assert all(r["standalone"]["first"] is None for r in final)
    print("Round   price   grouping   report   installed seats")
    for name, records in [("first", first), ("final", final)]:
        p, g, r, installed = summary(records)
        print(f"{name:7} {p:4} {g:10} {r:8}   {installed}")
    faster = sum(r["c"]["usage"][w][0] < r["self"]["usage"][w][0]
                 for r in final for w in WORK)
    assert faster == 48
    print(f"C used fewer guest instructions in {faster} of 48 paired observations.")
    if args.replay:
        replay(args.replay.resolve(), first, final)


if __name__ == "__main__":
    main()
