"""Check the recorded comparison and optionally repeat a full method."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
METHODS = ("primary", "bitvector", "single")
LENGTHS = {**{str(i): 512 for i in range(1, 9)},
           "frame-1": 4096, "frame-2": 4096, "warehouse-1": 9600, "warehouse-2": 9600}


def check_files():
    for folder in [HERE, HERE.parent / "suppliers"]:
        for name in ["TASK.sha256", "SUBMISSIONS.sha256"]:
            for line in (folder / name).read_text().splitlines():
                digest, file = line.split("  ", 1)
                assert sha256((folder / file).read_bytes()).hexdigest() == digest, file


def read(rows):
    return [json.loads(line) for line in rows.splitlines()]


def results(which):
    records = read((HERE / f"{which}.jsonl").read_text())
    assert [r["id"] for r in records] == list(LENGTHS)
    for row in records:
        seat, replay = row["id"], row["replay"]
        n = LENGTHS[seat]
        assert row["which"] == which and row["n"] == n and "invalid" not in row
        assert row["ms"] >= 0 and row["bytes"] > 0
        assert 0 < replay["maxFraction"] <= 1
        if n == 512:
            pair = row["paired"]
            for obs in (replay, pair["replay"]):
                assert (obs["samples"], obs["denials"]) == (969, 1541)
                assert len(obs["usage"]) == 6
                assert all(0 < used <= grant for used, grant in obs["usage"].values())
            assert pair["imageOps"] == pair["ceiling"]
            assert row["competitive"] and row["ceiling"] < pair["ceiling"]
            assert (row["noHigher"], row["noHigherEven"]) == (513, 257)
        else:
            counts = (9521, 12290) if n == 4096 else (11749, 28810)
            assert (replay["samples"], replay["denials"]) == counts
            assert replay["metered"] == sum(counts)
            assert replay["oversize"] == 3 and sum(replay["statuses"]) == sum(counts) + 3
        if n == 9600 and which != "single":
            expected = "analysis limit" if which == "primary" else "unproved loop at 67"
            assert row["failure"] == expected and "ceiling" not in row and "digest" not in row
        else:
            assert "failure" not in row and 0 < replay["largest"] <= row["ceiling"] < 2**32
            assert row["ceiling"] == max(row["at"].values())
            assert len(row["digest"]) == 64
    return records


def check_table(item, n):
    table = item.pop("table")
    assert len(table) == n + 1
    assert all(type(x) is int and 0 < x < 2**32 for x in table)
    encoded = json.dumps(table, separators=(",", ":")).encode()
    assert sha256(encoded).hexdigest() == item["digest"]
    assert max(table) == item["ceiling"]
    assert all(table[int(i)] == price for i, price in item["at"].items())
    return table


def compare(rows, expected):
    """Check TABLES=1 output, including every length and every non-timing field."""
    assert len(rows) == len(expected)
    margins = []
    for actual, frozen in zip(rows, expected):
        row = actual.copy()
        if "ceiling" in row:
            table = check_table(row, row["n"])
            if "paired" in row:
                pair = check_table(row["paired"], row["n"])
                margins.extend(b - a for a, b in zip(table, pair))
        assert row.pop("ms") >= 0
        assert row == {k: v for k, v in frozen.items() if k != "ms"}, frozen["id"]
    assert len(margins) == 4104 and min(margins) >= 0
    assert min(margins) == (28 if expected[0]["which"] == "bitvector" else 89)
    print(f"Matched all 12 scores and table hashes. Smallest payment margin {min(margins)}.")


def replay(which):
    env = dict(os.environ, TABLES="1", LORENZ=str(Path(os.environ["LORENZ"]).resolve()))
    for stage in ["controls", "control", "score"]:
        if which == "single":
            cmd = [sys.executable, "-B", "single.py", stage]
        elif stage == "controls":
            cmd = ["node", "controls.mjs", which]
        else:
            cmd = ["node", "score.mjs", which, stage]
        data = subprocess.check_output(cmd, text=True, env=env, cwd=HERE)
        if stage == "controls":
            print(data.rstrip())
        elif stage == "control":
            assert read(data)[0]["sha256"] == results(which)[2]["sha256"]
    return read(data)


def main():
    if not __debug__:
        raise SystemExit("Run without Python optimization so assertions are checked.")
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--tables", type=Path, help="compare existing TABLES=1 scoring output")
    group.add_argument("--replay", choices=METHODS, help="run the controls and score all entries again")
    args = parser.parse_args()
    check_files()
    primary, bv, single = (results(w) for w in METHODS)
    for i, (a, b, c) in enumerate(zip(primary, bv, single)):
        for field in ["sha256", "bytes", "paired"]:
            assert a.get(field) == b.get(field) == c.get(field)
        assert a["replay"]["largest"] == b["replay"]["largest"] == c["replay"]["largest"]
        if i < 8:
            assert a["digest"] == c["digest"]
    assert len({r["sha256"] for r in primary}) == 10
    assert primary[2]["sha256"] == primary[3]["sha256"]
    assert primary[10]["sha256"] == primary[11]["sha256"]
    print("Matched input hashes and 36 score summaries. Payments 8/8 for all three.")
    print("Fresh submissions 2/4 primary, 2/4 bit-vector, 4/4 single length.")
    if args.tables:
        tables = read(args.tables.read_text())
        which = tables[0]["which"]
        assert which in METHODS
        compare(tables, results(which))
    if args.replay:
        compare(replay(args.replay), results(args.replay))


if __name__ == "__main__":
    main()
