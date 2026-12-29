"""Test what balances can express and when pricing fails to select a plan.

Run from the repository root after lake build lorenz. All substitutions
and generated programs are written under a temporary directory.
"""

from argparse import ArgumentParser
from collections import Counter
from itertools import permutations
from pathlib import Path
from re import search
from subprocess import run
from tempfile import TemporaryDirectory

FIXTURES = Path(__file__).with_suffix("")
STOCK = Path("examples/stock")
NAMES = ("Boards", "Chips", "Calls")
RESOURCES = {"A": (1, 2, 0), "B": (1, 0, 1), "C": (0, 2, 1)}


def check(cli, *args, contains="", error=False):
    result = run([cli, *map(str, args)], capture_output=True, text=True, timeout=30)
    text = result.stderr if error else result.stdout
    if result.returncode != int(error) or contains not in text or (not error and result.stderr):
        raise AssertionError((args, result.returncode, result.stdout, result.stderr))
    return text


def settlement(cli, root):
    client, vendor = FIXTURES / "client.lor", FIXTURES / "vendor.lorlib"
    check(cli, "portable", client, "--header", contains="published=[[17,99]] spends=[Credits=4]")
    buyer, seller = client.read_text(), vendor.read_text()
    full, refusal = root / "full.lor", root / "refusal.lor"
    full.write_text(buyer)
    public = root / vendor.name
    public.write_text(seller)
    refusal.write_text(buyer.replace("buyer = 4", "buyer = 3")
                       .replace("17,99", "").replace("Credits = 4", "Credits = 0"))
    check(cli, "portable", refusal, "--header", contains="published=[[]] spends=[Credits=0]")
    check(cli, "trace", refusal, contains="quota Credits return 3")

    # Swap only the successful owners. First check the strong contract.
    swapped = seller.replace("pack seller out as pair;\n      pack buyer pair as trade;",
                             "pack buyer out as pair;\n      pack seller pair as trade;", 1)
    other = root / "swapped.lorlib"
    other.write_text(swapped)
    check(cli, "check", other, contains="cannot prove ensures", error=True)

    # Keep exit and delivery guarantees. Remove only balance postconditions.
    for path in (public, other):
        path.write_text("".join(line for line in path.read_text().splitlines(keepends=True)
                                if ".balance ==" not in line))
    check(cli, "check", other, "--against", public)
    check(cli, "check", full)
    check(cli, "portable", full, 31, 9, 1, "--published", "17,99",
          contains="cannot prove published", error=True)
    check(cli, "relink", full, public, other, error=True,
          contains="observed published=[[17]] spends=[Credits=1]")

    # Close after the first trade. Both return the same aggregate balance.
    head = buyer[:buyer.index("    if split seller 3")] + buyer[buyer.index("    merge seller"):]
    head = head.replace("17,99", "17").replace("Credits = 4", "Credits = 1")
    direct, reversed_ = root / "direct.lor", root / "reversed.lor"
    direct.write_text(head)
    reversed_.write_text(head.replace(vendor.name, other.name))
    check(cli, "compare", direct, reversed_, 5, contains="same drops and publications and spending")
    admission = check(cli, "funding", direct, 9, contains="peak=4 net=1 returned=3")
    if admission != check(cli, "funding", reversed_, 9):
        raise AssertionError("different aggregate funding")
    check(cli, "trace", direct, contains="quota Credits merge 3")
    check(cli, "trace", reversed_, contains="quota Credits merge 0")
    # The target promise includes the full event history. Public outputs
    # and aggregate funding alone cannot justify substituting this module.
    image = root / "first.wasm"
    check(cli, "compile", direct, image, "--from-header")
    check(cli, "certify", direct, image, "--from-header")
    check(cli, "certify", reversed_, image, "--from-header", error=True,
          contains="wrong admission, usage or events")
    print("Same first record and aggregate funding. Different audit events and follow-up results.")


def job(name, records):
    emit = " ".join(f"push out {r};" for r in records)
    if name == "A":
        return f"""
  call inventory(boards, chips) as (stock);
  call assemble(stock);
  match stock {{ left {{ {emit} }} right {{}} }}
  call count(stock) as (boards, chips);"""
    # A refused second split must refund the first one.
    resource, quantity = {"B": ("boards", 1), "C": ("chips", 2)}[name]
    return f"""
  if split {resource} {quantity} as part {{
    if split calls 1 as callFee {{
      spend part; spend callFee;
      {emit}
    }} else {{ merge part into {resource}; }}
  }} else {{}}"""


def plan(k, size, order):
    """Predict the result from three resource bundles before invoking Lorenz."""
    grants = k, 2*k, k
    left, words, body = grants, [], []
    copies = Counter()
    for name in order:
        # Stable job, copy and record numbers across all trial orders.
        base = 100 * (1 + "ABC".index(name)) + 10 * copies[name]
        copies[name] += 1
        records = [base + i for i in range(size if name == "A" else 2)]
        body.append(job(name, records))
        rest = tuple(x - y for x, y in zip(left, RESOURCES[name]))
        if min(rest) >= 0:
            left = rest
            words.extend(records)
    spends = ", ".join(f"{n} = {g-r}" for n, g, r in zip(NAMES, grants, left))
    data = ",".join(map(str, words))
    return len(words), f"""use "stock.lorlib";
pool steps 512 cells 128 frames 1 publishes ([{data}]) spends ({spends})
  with (quota(Boards) boards = {k}, quota(Chips) chips = {2*k}, quota(Calls) calls = {k}) {{
  array out;{''.join(body)}
  publish out;
}}
"""


def threshold(cli, path):
    # The first denied gate at one step less checks the reported threshold.
    report = check(cli, "funding", path, 128)
    draw = int(search(r"minimum draw=(\d+)", report)[1])
    check(cli, "run", path, draw, 128, 1)
    check(cli, "run", path, draw-1, 128, 1, error=True, contains="first unfunded gate")
    return draw


def frontier(rows):
    # The same order has to work for both providers in the last column.
    for budget, wanted, count, overlap in [(60, 4, 6, 0), (61, 6, 6, 6), (69, 7, 52, 44)]:
        options = []
        for side in (0, 1):
            feasible = {order: n for order, n, draws in rows if draws[side] <= budget}
            if min(draws[side] for _, n, draws in rows if n >= wanted) != budget:
                raise AssertionError((budget, side, wanted))
            if max(feasible.values()) != wanted:
                raise AssertionError((budget, side, feasible))
            options.append({order for order, n in feasible.items() if n == wanted})
        both = options[0] & options[1]
        if any(len(x) != count for x in options) or len(both) != overlap:
            raise AssertionError((budget, both))
        print(f"{budget} steps, {wanted} records. Optimal orders "
              f"{len(options[0])} and {len(options[1])}, {len(both)} common.")


def portfolios(cli, root):
    stock = root / "stock.lorlib"
    stock.write_text((STOCK / stock.name).read_text())
    alternate = root / "chips-first.lorlib"
    alternate.write_text((STOCK / alternate.name).read_text())
    check(cli, "check", alternate, "--against", stock)
    path, other = root / "plan.lor", root / "other.lor"
    rows = []
    samples = [(1, 3, {2: 4, 3: 2}), (2, 3, {4: 12, 6: 6, 7: 72}), (1, 4, {2: 4, 4: 2})]
    for k, size, expected in samples:
        counts = Counter()
        for order in sorted(set(permutations("ABC" * k))):
            records, source = plan(k, size, order)
            path.write_text(source)
            price = check(cli, "portable", path, "--header", contains="portable header proved")
            if k == 2:
                if "steps<=132 cells<=46 frames<=1" not in price:
                    raise AssertionError(price)
                other.write_text(source.replace(stock.name, alternate.name))
                check(cli, "check", other, contains="verified steps=512")
                rows.append(("".join(order), records, (threshold(cli, path), threshold(cli, other))))
            check(cli, "check", path, contains="verified steps=512")
            counts[records] += 1
        print(f"Grants ({k},{2*k},{k}), A produces {size}. "
              f"{sum(counts.values())} orders by published length {dict(sorted(counts.items()))}")
        best = size*k + (k//2 if size == 3 else 0)
        if max(counts) != best or counts != expected:
            raise AssertionError(counts)
    frontier(rows)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--lorenz", type=Path, default=Path(".lake/build/bin/lorenz"))
    cli = parser.parse_args().lorenz
    with TemporaryDirectory() as temp:
        settlement(cli, Path(temp))
        portfolios(cli, Path(temp))
