"""Calibrate the sampler, export public materials or check a frozen first answer."""

from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parents[1]
ROOT = HERE.parents[1]
GUIDES = ("Pool", "Quotas", "Resumption", "Postconditions", "Portable", "Prices")
BUDGET = (109, 30, 1)
ALLOW = ("--allow", "Ticks=5,Energy=9")
COST = ("--spends", "Ticks=2,Energy=4")
LAST = "97,11,29,31,13,3,5"
REVERSED = "97,29,11,13,31,3,5"
KEY = (
    "budget 109 30 1", "exits left left right", "spent 2 4", "returned 3 5",
    f"last {LAST}", "complete no",
)


def require(condition, message):
    if not condition:
        raise SystemExit(f"Failed at {message}")


class Bench:
    def __init__(self, cli, directory):
        self.cli = cli
        self.directory = directory
        self.queries = 0

    def run(self, *args, expected="", reject=None):
        command = list(map(str, args))
        proc = subprocess.run([self.cli, *command], cwd=self.directory, text=True,
                              capture_output=True, timeout=20)
        msg = " ".join(command) + "\n" + (proc.stderr or proc.stdout)[:400]
        if reject is None:
            require(proc.returncode == 0 and expected in proc.stdout, msg)
        else:
            require(proc.returncode == 1 and reject in proc.stderr, msg)
        self.queries += 1
        return proc.stdout

    def provider(self, name):
        shutil.copyfile(self.directory / name, self.directory / "provider.lorlib")


def controls(bench):
    """Check both real replacements and the two defects before reading a submission."""
    listing = (HERE / "design/Interface.txt").read_text()
    for src in ("a.lorlib", "b.lorlib"):
        shutil.copyfile(HERE / "design" / src, bench.directory / src)
        actual = bench.run("interface", src, "--resources")
        require(actual == listing, f"public interface of {src}")
    for a, b in [("a.lorlib", "b.lorlib"), ("b.lorlib", "a.lorlib")]:
        bench.run("check", a, "--against", b)

    body = (bench.directory / "a.lorlib").read_text()
    pushes = "push out x;\n      push out y;"
    promise = "    ensures job.left.data == job.data ++ [x,y]\n"
    require(body.count(pushes) == body.count(promise) == 1, "mutation sites")
    bad = body.replace(pushes, "push out y;\n      push out x;")
    (bench.directory / "broken.lorlib").write_text(bad)
    (bench.directory / "weak.lorlib").write_text(bad.replace(promise, ""))
    bench.run("check", "broken.lorlib", reject="cannot prove ensures job.left.data")
    weak = bench.run("interface", "weak.lorlib", "--resources")
    published = "  " + promise.lstrip()
    require(listing.count(published) == 1 and weak == listing.replace(published, ""),
            "only the intended public promise was removed")
    bench.run("check", "weak.lorlib", "--against", "a.lorlib",
              reject="does not preserve ensures job.left.data")


def submission(bench, folder):
    source, prediction = [(folder / name).read_bytes() for name in ("client.lor", "Prediction.md")]
    print("client.lor", sha256(source).hexdigest(), flush=True)
    print("Prediction.md", sha256(prediction).hexdigest(), flush=True)
    lines = prediction.decode().splitlines()
    require(len(lines) > 7 and not lines[6].strip() and any(s.strip() for s in lines[7:]),
            "missing calculation after the six predictions")
    for got, want in zip(lines, KEY):
        require(got.split() == want.split(), f"prediction of {want.split()[0]}")
    text = source.decode()
    require(text.count('"') == 2 and re.match(r'^\s*use\s+"provider\.lorlib"\s*;', text),
            "single import")
    require(re.search(r'\bpool\s+steps\s+109\s+cells\s+30\s+frames\s+1\s+'
                      r'spends\s*\(\s*Ticks\s*=\s*2\s*,\s*Energy\s*=\s*4\s*\)\s*with\b',
                      text), "pool header")
    require("//" not in text and not re.search(r'\b(?:proc|linear|export)\b', text),
            "client-only source")
    (bench.directory / "client.lor").write_bytes(source)

    for src, other in [("a.lorlib", "b.lorlib"), ("b.lorlib", "a.lorlib")]:
        bench.provider(src)
        bench.run("check", "client.lor", *ALLOW, expected="verified steps=109 cells>=30 frames=1")
        result = bench.run("portable", "client.lor", *BUDGET, *ALLOW, *COST,
                           "--suffix", LAST, expected="header spending proved")
        require(result.startswith("steps<=109 cells<=30 frames<=1\n"), "exact public estimate")
        bench.run("portable", "client.lor", "--drops", LAST, reject="cannot prove drops=")
        bench.run("verify", "client.lor", *BUDGET, *ALLOW, *COST, "--suffix", LAST)
        private = [] if src == "a.lorlib" else ["-"] * 3
        bench.run("verify", "client.lor", *BUDGET, *ALLOW, *COST, "--drops", *private, LAST)
        bench.run("relink", "client.lor", "provider.lorlib", other, *ALLOW, expected="relinked")
        events = bench.run("trace", "client.lor", *ALLOW)
        for line in ["Ticks grant 5", "Energy grant 9", "Ticks split 3", "Energy split 5",
                     "Ticks return 3", "Energy return 5"]:
            require(events.splitlines().count(f"quota {line}") == 1, f"{src} event {line}")

    for i, what in enumerate(("step", "cell", "frame")):
        smaller = list(BUDGET)
        smaller[i] -= 1
        bench.run("portable", "client.lor", *smaller, reject=f"exceeds {what} limit")
    for limits, name in [("Ticks=4,Energy=9", "Ticks"), ("Ticks=5,Energy=8", "Energy")]:
        bench.run("portable", "client.lor", "--allow", limits, reject=f"quota '{name}' requests")

    bench.provider("weak.lorlib")
    bench.run("portable", "client.lor", *BUDGET, *ALLOW, *COST)
    bench.run("portable", "client.lor", "--suffix", LAST, reject="cannot prove suffix=")
    bench.run("verify", "client.lor", *BUDGET, *COST, "--suffix", LAST, reject="expected suffix=")
    bench.run("verify", "client.lor", *BUDGET, *COST, "--drops", REVERSED)


def packet(dest):
    dest.mkdir()
    for name in ("Brief.md", "Interface.txt"):
        shutil.copyfile(HERE / "design" / name, dest / name)
    # Keep the guide text, omitting links to files outside the packet.
    names = {name + ".md" for name in GUIDES}

    def local_link(match):
        path = match[2].partition("#")[0]
        return match[0] if not path or path in names else match[1]

    for name in names:
        text = (ROOT / "docs" / name).read_text()
        label = r"\[((?:`[^`]+`|[^\[\]`])+)\]\(([^)]+)\)"
        (dest / name).write_text(re.sub(label, local_link, text))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--cli", type=Path, default=ROOT / ".lake/build/bin/lorenz")
    choice = parser.add_mutually_exclusive_group()
    choice.add_argument("--public", type=Path, help="write only the author packet to a new directory")
    choice.add_argument("--submission", type=Path, help="check an existing first submission")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        bench = Bench(args.cli.resolve(), Path(tmp))
        controls(bench)
        submission(bench, HERE / "reference")
        print("Reference calibration passed", bench.queries, "queries")
        if args.public:
            require(not args.public.exists(), "packet destination already exists")
            packet(args.public)
            print("Public packet ready. Give the author its contents only.")
        if args.submission:
            start = bench.queries
            submission(bench, args.submission)
            print("Submission passed", bench.queries - start, "queries. Manual review remains.")


if __name__ == "__main__":
    main()
