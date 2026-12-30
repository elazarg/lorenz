"""Predict the moves of libstdc++ 15.2 stable_partition before running it."""
import argparse
from itertools import product
from math import gcd
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parents[3]
HERE = Path(__file__).resolve().parent
ROW = re.compile(r"cells=(\d+)\.\.(\d+|inf) draw=\d+ work=\d+ peak=(\d+) "
                 r"frames=0 drops=\[\[\]\] spends=\[Moves=(\d+)\]")


def groups():
    for n in range(10):
        for members in product("01", repeat=n):
            yield "small", "".join(members)
    for n in (16, 31, 32, 127, 128, 255, 256, 1024, 4096):
        yield "none", "0" * n
        yield "all", "1" * n
        yield "alternating-0", ("01" * n)[:n]
        yield "alternating-1", ("10" * n)[:n]
        yield "halves", "0" * (n // 2) + "1" * (n - n // 2)
        yield "periodic", ("1110000" * n)[:n]


def partition(bits, scratch):
    """Exclude the already selected prefix and buffer construction."""
    bits = bits.lstrip("1")
    n = len(bits)
    if n < 2:
        return 0
    if n <= scratch:
        return n + bits.count("0")
    left, right = bits[:n // 2], bits[n // 2:]
    # Rotate the unselected left tail past the selected right prefix.
    # Each cycle of the rotation saves one swap. A swap costs three moves.
    a, b = left.count("0"), right.count("1")
    return partition(left, scratch) + partition(right, scratch) + 3 * (a + b - gcd(a, b))


def requests(bits):
    n = len(bits.lstrip("1"))
    while n:
        yield n
        n = (n + 1) // 2 if n > 1 else 0


def setup(size):
    return size + 1 if size else 0


def client(bits):
    """A closed resource model, in which storage selects the debit."""
    sizes = list(requests(bits))
    charges = {b: setup(b) + partition(bits, b) for b in [*sizes, 0]}
    lines = [f"pool with (quota(Moves) purse = {max(1, max(charges.values()))}) {{",
             "  array scratch;"]

    def pay(size, pad):
        if size:
            lines.append(pad + "cancel scratch;")
        lines.append(pad + "drop scratch;")
        if charges[size]:
            lines.append(pad + f"if split purse {charges[size]} as fee {{ spend fee; }} else {{}}")

    def attempt(i, pad):
        if i == len(sizes):
            pay(0, pad)
            return
        lines.extend([pad + f"issue scratch {sizes[i]};", pad + "match scratch {", pad + "  left {"])
        pay(sizes[i], pad + "    ")
        lines.extend([pad + "  }", pad + "  right {"])
        attempt(i + 1, pad + "    ")
        lines.extend([pad + "  }", pad + "}"])

    attempt(0, "  ")
    return "\n".join([*lines, "}", ""])


def predict(compiler, path, bits):
    path.write_text(client(bits))
    out = subprocess.check_output([compiler, "explore", path, "2"], text=True)
    capacities = []
    header, *rows = out.splitlines()
    if not header.startswith("minimum for cells>=2 ") or not rows or "..inf " not in rows[-1]:
        raise ValueError("need a complete profile from two cells up")
    for line in rows:
        row = ROW.fullmatch(line)
        if not row:
            raise ValueError(line)
        start, stop, peak, cost = row.groups()
        if int(start) != len(capacities) + 2:
            raise ValueError("noncontiguous profile")
        end = len(bits) + 2 if stop == "inf" else int(stop) - 1
        if end <= len(capacities):
            raise ValueError("empty profile row")
        capacities.extend([(int(peak) - 2, int(cost))] * (end - len(capacities)))
    if len(capacities) != len(bits) + 2:
        raise ValueError("incomplete funding profile")
    return capacities


def observe(executable, bits, predictions):
    sizes = list(requests(bits))
    output = subprocess.check_output([executable], input=bits + "\n", text=True)
    for cap, (line, (chosen, moves)) in enumerate(zip(output.splitlines(), predictions, strict=True)):
        attempts = []
        for size in sizes:
            attempts.append(size)
            if size <= cap:
                break
        expected = [cap, moves, setup(chosen), chosen, *attempts]
        actual = list(map(int, line.split()))
        if actual != expected:
            raise ValueError(f"n={len(bits)} {bits[:64]} expected {expected}, got {actual}")


def strict_peak(bills):
    return max(bills) > max(bills[0], bills[-1])


def ranges(bills):
    return [(i, x) for i, x in enumerate(bills) if i == 0 or x != bills[i - 1]]


def compare(compiler, cxx):
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "client.lor"
        executable = Path(tmp) / "measure"
        cases = list(groups())
        predictions = [predict(compiler, path, bits) for _, bits in cases]
        print("profiles", len(predictions), "native probes", sum(map(len, predictions)), flush=True)
        # The replacement allocator records attempts and grant in shared state.
        for opt in ["-O2", "-O0"]:
            subprocess.run([cxx, "-std=c++20", opt, "-fno-assume-sane-operators-new-delete",
                            "-Wall", "-Wextra", "-Werror", "-pedantic",
                            HERE / "measure.cpp", "-o", executable], check=True)
            for (_, bits), bills in zip(cases, predictions, strict=True):
                observe(executable, bits, bills)
            print(opt, "all native observations agree", flush=True)
        for label, small in [("small", True), ("large", False)]:
            group = [(kind, bits, rows) for (kind, bits), rows in zip(cases, predictions, strict=True)
                     if (kind == "small") == small]
            for subtract in [False, True]:
                extra = "excluding setup" if subtract else "including setup"
                peaks = []
                for kind, bits, rows in group:
                    costs = [moves - (setup(chosen) if subtract else 0) for chosen, moves in rows]
                    if strict_peak(costs):
                        peaks.append((kind, bits, costs))
                print(label, extra, "strict interior peak", len(peaks), "of", len(group))
                if peaks:
                    kind, bits, costs = peaks[0]
                    print("first", kind, len(bits), bits[:32], ranges(costs))
                if not small:
                    for kind, bits, costs in peaks:
                        if len(bits) == 4096 and "1" in bits and "0" in bits:
                            print(kind, len(bits), ranges(costs))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lorenz", type=Path, default=ROOT / ".lake/build/bin/lorenz")
    parser.add_argument("--cxx", default="g++")
    parser.add_argument("--client", help="print just the model for this bit string")
    args = parser.parse_args()
    if args.client is None:
        compare(args.lorenz.resolve(), args.cxx)
    elif re.fullmatch("[01]{0,4096}", args.client):
        print(client(args.client), end="")
    else:
        parser.error("expected up to 4096 readiness bits")
