"""Can the client release each result immediately and still promise all of them?"""

from argparse import ArgumentParser
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

ROOT = Path(__file__).resolve().parents[2]
CLIENT = "client.lor"


class Bench:
    def __init__(self, cli, folder):
        self.cli, self.folder = cli, Path(folder)

    def run(self, *args, reject=None, expect=""):
        result = subprocess.run([self.cli, *map(str, args)], cwd=self.folder,
                                capture_output=True, text=True, timeout=20)
        if reject:
            if result.returncode != 1 or reject not in result.stderr:
                raise AssertionError((args, reject, result.returncode, result.stderr, result.stdout))
        elif result.returncode or expect not in result.stdout:
            raise AssertionError((args, expect, result.returncode, result.stderr, result.stdout))
        return result.stdout

    def providers(self, decoy=False):
        # Give both implementations the same public price even when only one
        # uses a temporary. The decoy needs room for one more push.
        steps, cells, growth = (16, 8, 2) if decoy else (8, 4, 1)
        temp = "array tmp; " + ("push tmp 17; " if decoy else "") + "drop tmp;"
        for name, private in [("plain", ""), ("scratch", temp)]:
            (self.folder / f"{name}.lorlib").write_text(f"""proc sample(array out, word x)
  budget steps s + {steps} cells 2*s + {cells} frames 1 growth {growth}
  ensures out.contents == out.contents ++ [x] {{
  {private}
  push out x;
}}
""")
        a, b = "plain.lorlib", "scratch.lorlib"
        if self.run("interface", a, "--resources") != self.run("interface", b, "--resources"):
            raise AssertionError("Public listings differ")
        self.run("check", a, "--against", b)
        self.run("check", b, "--against", a)

    def client(self, provider, words, policy, header=""):
        lines = [f'use "{provider}.lorlib";', f"pool {header} {{"]
        for i, word in enumerate(words):
            lines += [f"  array a{i};", f"  call sample(a{i}, {word});"]
            if policy != "hold":
                lines.append(f"  {policy} a{i};")
        if policy == "hold":
            lines.extend(f"  drop a{i};" for i in range(len(words)))
        (self.folder / CLIENT).write_text("\n".join(lines + ["}"]) + "\n")


def sweep(bench, n, policy, baseline):
    words = [17 + 6 * i for i in range(n)]
    hold = policy == "hold"
    publish = policy == "publish"
    if baseline:
        cells = 5 * n if hold else 4 * n + 1
    else:
        cells = 4 * n + 1 if hold else 5
    peak = 2 * n if hold else 2
    # Each sample pays for one array, one word argument, a call and a release.
    quote = f"steps<={11 * n} cells<={cells} frames<=1"
    header = ""
    if publish:
        results = ",".join(f"[{x}]" for x in words)
        header = f"steps {11 * n} cells {cells} frames 1 publishes ({results})"
    for provider in ["plain", "scratch"]:
        bench.client(provider, words, policy, header)
        scratch = provider == "scratch"
        work = (9 if scratch else 7) * n
        audit = words
        if scratch:
            audit = ["-"] * n + words if hold else [item for x in words for item in ("-", x)]
        bench.run("explore", CLIENT, 1,
                  expect=f"cells={peak}..inf draw={work} work={work} peak={peak} frames=1")
        bench.run("verify", CLIENT, work, peak, 1, "--drops", *audit)
        bench.run("portable", CLIENT, expect=quote)
        if not baseline:
            bench.run("portable", CLIENT, 11 * n, cells - 1, 1,
                      reject=f"portable estimate exceeds cell limit {cells - 1}")
        if publish:
            bench.run("check", CLIENT)
            bench.run("portable", CLIENT, "--header", expect=quote)
            bench.run("portable", CLIENT, "--published", *words, expect=quote)
            bench.run("verify", CLIENT, work, peak, 1, "--published", *words)
            if n == 2:
                # A publication claim names the entire list, even when a suffix matches.
                bench.run("portable", CLIENT, "--published", 23, reject="cannot prove")
                bench.run("verify", CLIENT, work, peak, 1, "--published", 23,
                          reject=f"at {peak} cells, expected")
        else:
            miss = n > 1 and not hold
            bench.run("portable", CLIENT, "--suffix", *words,
                      reject="cannot prove suffix=" if miss else None)
            bench.run("verify", CLIENT, work, peak, 1, "--suffix", *words,
                      reject="expected suffix=" if miss and scratch else None)
            if miss:
                bench.run("portable", CLIENT, "--suffix", words[-1])
                if n > 2:
                    bench.run("portable", CLIENT, "--suffix", *words[-2:], reject="cannot prove suffix=")
    if publish:
        bench.run("relink", CLIENT, "scratch.lorlib", "plain.lorlib")
    proved = "last only" if policy == "drop" and n > 1 else "all"
    print(f"{n:2}  {policy:7}  {peak:6}  {cells:8}  {proved}")


def repeated(bench, baseline):
    # An explicit loop lets the portable estimate reuse temporary storage.
    for policy in (["drop"] if baseline else ["drop", "publish"]):
        source = f'use "scratch.lorlib"; pool {{ repeat 64 {{ array a; call sample(a, 17); {policy} a; }} }}'
        (bench.folder / CLIENT).write_text(source)
        bench.run("verify", CLIENT, 640, 2, 1, "--drops", *(["-", 17] * 64))
        bench.run("portable", CLIENT, expect="steps<=768 cells<=5 frames<=1")
        bench.run("portable", CLIENT, "--suffix", 17, 17, reject="cannot prove suffix=")
        if policy == "publish":
            bench.run("portable", CLIENT, "--published", *([17] * 64))
    print("Repeating one sample 64 times needs 2 linked cells and a portable estimate of 5.")


def decoy(bench, baseline):
    bench.providers(decoy=True)
    # A private [17] follows the mistaken [99]. The suffix really is
    # [[17],[23]], even though the first client result is wrong.
    for policy in (["drop"] if baseline else ["drop", "publish"]):
        bench.client("scratch", [99, 23], policy)
        bench.run("verify", CLIENT, 24, 3, 1, "--drops", 17, 99, 17, 23)
        bench.run("verify", CLIENT, 24, 3, 1, "--suffix", 17, 23)
        bench.run("portable", CLIENT, "--suffix", 17, 23, reject="cannot prove suffix=")
    bench.client("plain", [99, 23], "drop")
    bench.run("verify", CLIENT, 24, 3, 1, "--suffix", 17, 23, reject="expected suffix=")
    print("A private [17] makes the linked suffix pass despite a first client result of [99].")
    if baseline:
        return
    for provider in ["plain", "scratch"]:
        bench.client(provider, [99, 23], "publish", "steps 38 cells 17 frames 1 publishes ([17],[23])")
        bench.run("check", CLIENT, reject="at 17 cells, expected")
        bench.run("portable", CLIENT, "--header", reject="cannot prove")
        bench.run("verify", CLIENT, 24, 3, 1, "--published", 17, 23, reject="at 3 cells, expected")
        bench.run("portable", CLIENT, "--published", 17, 23, reject="cannot prove")
        bench.run("verify", CLIENT, 24, 3, 1, "--published", 99, 23)
        bench.run("portable", CLIENT, "--published", 99, 23)
    bench.client("scratch", [17, 23], "drop", "steps 38 cells 17 frames 1 publishes ()")
    bench.run("check", CLIENT)
    bench.run("portable", CLIENT, "--header")
    print("Both providers preserve the actual publications [99], [23] and reject [17], [23].")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--lorenz", type=Path, default=ROOT / ".lake/build/bin/lorenz")
    parser.add_argument("--baseline-only", action="store_true", help="run the drop and suffix controls alone")
    args = parser.parse_args()
    with TemporaryDirectory() as folder:
        bench = Bench(args.lorenz.resolve(), folder)
        bench.providers()
        print("Cells and portable results for distinct samples with both providers")
        print(" n  policy   linked  portable  proved (suffix or publication)")
        for n in (1, 2, 4, 8, 16, 32, 64):
            for policy in (["drop", "hold"] if args.baseline_only else ["drop", "hold", "publish"]):
                sweep(bench, n, policy, args.baseline_only)
        repeated(bench, args.baseline_only)
        decoy(bench, args.baseline_only)


if __name__ == "__main__":
    main()
