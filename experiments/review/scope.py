"""Compare the questions asked by check and portable on the numeric pools at 68d08a0."""

from argparse import ArgumentParser
from pathlib import Path
from tempfile import TemporaryDirectory
import re
import subprocess

ROOT = Path(__file__).resolve().parents[2]

# Keep the denominator fixed when other examples are added.
POOLS = """
batch/early batch/publish batch/recover batch/retry drain duet graph/kruskal
ingest insert log/client log/compact prepare quotas/batch quotas/cache
quotas/charge quotas/delegate quotas/divide quotas/exact quotas/lease quotas/log
quotas/pair quotas/priority quotas/retry segmented-delta stack stock/line
stock/receipts telemetry
""".split()


def query(cli, mode, file, *args, misses=(), cwd=ROOT):
    result = subprocess.run([cli, mode, file, *args], cwd=cwd, text=True,
                            capture_output=True, timeout=20)
    if result.returncode == 0:
        return True, result.stdout
    if result.returncode == 1 and any(m in result.stderr for m in misses):
        return False, result.stderr
    raise AssertionError((mode, file, args, result.returncode, result.stderr))


def measure(cli, name, baseline, corpus):
    file = corpus / f"examples/{name}.lor"
    source = file.read_text()
    header = re.search(r"^pool steps (\d+) cells (\d+) frames (\d+)([^{]*)\{", source, re.M)
    if not header:
        raise ValueError(f"Expected a numeric header in {file}")
    budget = header.group(1, 2, 3)
    data = re.search(r"delivers\s*\(([^)]*)\)", header[4])
    cost = re.search(r"spends\s*\(([^)]*)\)", header[4])
    arrays = [x.replace(" ", "") or "-" for x in re.findall(r"\[([^\]]*)\]", data[1])] if data else []
    drops = ["--drops", *arrays] if data else []
    spends = ["--spends", cost[1].replace(" ", "")] if cost else []

    # With limits, check additionally asks whether the static estimate fits.
    linked, _ = query(cli, "check", file)
    static, _ = query(cli, "check", file, *budget, misses=("static estimate exceeds",))
    reasons = ("portable estimate exceeds", "cannot prove spends=", "cannot prove drops=")
    admission, message = query(cli, "portable", file, misses=reasons[:1])
    full, _ = query(cli, "portable", file, *spends, *drops, misses=reasons)
    if not baseline:
        strict, _ = query(cli, "portable", file, "--header", misses=reasons)
        if strict != full:
            raise AssertionError(f"Repeating the clauses disagrees with --header in {file}")

    # Price and observation are separate questions. Test each observation
    # again at the public estimate, including when the original budget missed.
    quote = re.search(r"steps<=(\d+) cells<=(\d+) frames<=(\d+)", message).groups()

    def prove(option, *args):
        return query(cli, "portable", file, *quote, option, *args,
                     misses=(f"cannot prove {option[2:]}=",))[0]

    return (linked, static, admission, full, prove(*spends) if cost else None,
            prove(*drops) if data else None, prove("--suffix", *arrays) if arrays else None)


def wrong_header(cli, baseline, corpus):
    # Start with the example whose entire drop history is provable.
    source = (corpus / "examples/quotas/cache.lor").read_text()
    with TemporaryDirectory() as tmp:
        file = "wrong.lor"
        Path(tmp, file).write_text(source.replace("delivers ([])", "delivers ([17])"))
        ok, observed = query(cli, "check", file, cwd=tmp, misses=("at 7 cells, expected drops=[[17]]",))
        if ok or "observed drops=[[]]" not in observed:
            raise AssertionError(observed)
        query(cli, "portable", file, cwd=tmp)
        print("Changed only the header to [17]. Linked check sees [] at 7 cells. Admission passes.")
        options = [("--drops", "17")]
        if not baseline:
            options.append(("--header",))
        for flags in options:
            proved, message = query(cli, "portable", file, *flags, cwd=tmp, misses=("cannot prove drops=",))
            if proved:
                raise AssertionError(message)
            print(f"portable {' '.join(flags)} cannot prove the changed claim")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--lorenz", type=Path, default=ROOT / ".lake/build/bin/lorenz")
    parser.add_argument("--corpus", type=Path, default=ROOT,
                        help="tree with examples/ and lib/ from a fixed revision")
    parser.add_argument("--baseline-only", action="store_true", help="skip the new --header checks")
    parser.add_argument("--details", action="store_true", help="print each example in summary order")
    args = parser.parse_args()
    cli = args.lorenz.resolve()
    corpus = args.corpus.resolve()
    rows = [measure(cli, name, args.baseline_only, corpus) for name in POOLS]
    if args.details:
        for name, row in zip(POOLS, rows):
            print(name, *[{True: "yes", False: "no", None: "-"}[x] for x in row])
    questions = [
        ("check", 28, 28),
        ("check with the header limits repeated", 12 if args.baseline_only else 13, 28),
        ("portable", 12, 28),
        ("portable with all header observations repeated", 6, 28),
        ("portable --spends at the portable estimate", 11, 13),
        ("portable --drops at the portable estimate", 1, 21),
        ("portable --suffix for the same arrays at the portable estimate", 5 if args.baseline_only else 7, 21),
    ]
    for (label, expected, total), column in zip(questions, zip(*rows), strict=True):
        count = column.count(True), len(column) - column.count(None)
        print(f"{count[0]}/{count[1]} {label}")
        if count != (expected, total):
            raise AssertionError((label, count, (expected, total)))
    if not args.baseline_only:
        print("portable --header agrees with explicit observations on all 28 examples")
    wrong_header(cli, args.baseline_only, corpus)


if __name__ == "__main__":
    main()
