"""Assembly requires two independent resources and returns both on failure."""

from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

from source import ROOT, expect, invoke

EX = ROOT / "examples/stock"
BOARDS, CHIPS = EX / "stock.lorlib", EX / "chips-first.lorlib"
CLIENT = EX / "line.lor"
GUARD = "stock.boards >= 1 && stock.chips >= 2"


def inventories(tmp):
    for src in [BOARDS, CHIPS]:
        (tmp / src.name).write_text(src.read_text())
    template = CLIENT.read_text()
    template = template[:template.index("pool ")] + "pool " + template[template.index("with ("):]
    path = tmp / "client.lor"
    count = 0
    for boards, chips in product(range(6), range(10)):
        kits = min(4, boards, chips // 2)
        paid = f"Boards={kits},Chips={2*kits}"
        words = [1] * kits + [0] * (4 - kits) + [boards - kits, chips - 2*kits]
        for src in [BOARDS, CHIPS]:
            path.write_text(template.replace("stock.lorlib", src.name)
                            .replace("boards = 3", f"boards = {boards}")
                            .replace("chips = 5", f"chips = {chips}"))
            # Each successful attempt costs nine including dispatch, a
            # first-part shortage costs three, a second-part shortage seven.
            first = boards if src == BOARDS else chips // 2
            short = 3 if kits == first else 7
            # The rest includes the loop and six pushes into a growing buffer.
            work = 35 + 9 * kits + short * (4 - kits)
            result = ",".join(map(str, words))
            invoke("portable", path, 78, 21, 1, "--spends", paid, "--suffix", result)
            invoke("verify", path, work, 15, 1, "--drops", result, "--spends", paid)
            expect(f"minimum draw={work} ", invoke("funding", path, 15))
            count += 1
    print(f"Stock: {count} inventory and provider combinations matched the independent calculation.")


def substitution(tmp):
    invoke("portable", CLIENT, 78, 20, 1, reject=True)
    invoke("check", BOARDS, "--against", CHIPS)
    invoke("check", CHIPS, "--against", BOARDS)
    expect("spends=[Boards=2,Chips=4]", invoke("relink", CLIENT, BOARDS, CHIPS))
    (tmp / CHIPS.name).write_text(CHIPS.read_text())
    other = tmp / "other.lor"
    other.write_text(CLIENT.read_text().replace(BOARDS.name, CHIPS.name))
    same = invoke("compare", CLIENT, other, 15)
    expect("same drops and spending", same)
    expect("left minimum draw=67", same)
    expect("right minimum draw=59", same)
    expect("minimum cells=15 ", invoke("require", CLIENT, 67, 1, "--spends", "Chips=4"))

    wrapper = tmp / "wrapper.lorlib"
    wrapper.write_text(f"""use "contract.lorlib";
    proc forward(Stock stock) returns ((Stock | Stock) stock)
        ensures stock.left when {GUARD} {{
      call assemble(stock);
    }}""")
    provider = tmp / "contract.lorlib"
    src = BOARDS.read_text()
    provider.write_text(src)
    invoke("check", wrapper)
    for weaker in [GUARD.replace(">= 1", ">= 2"), GUARD.replace(">= 2", ">= 3"),
                   GUARD + " && stock.chips <= 8"]:
        provider.write_text(src.replace(GUARD, weaker))
        invoke("check", provider)
        expect("does not preserve ensures stock.left when",
               invoke("check", provider, "--against", BOARDS, reject=True))
        invoke("check", BOARDS, "--against", provider)
        expect("in 'forward', cannot prove ensures stock.left when", invoke("check", wrapper, reject=True))
    for overclaim in ["stock.boards >= 1", "stock.chips >= 2",
                      GUARD.replace(">= 1", ">= 0"), GUARD.replace(">= 2", ">= 1")]:
        provider.write_text(src.replace(GUARD, overclaim))
        expect("in 'assemble', cannot prove ensures stock.left when", invoke("check", provider, reject=True))
    provider.write_text(src.replace("merge board into boards;", "spend board;"))
    expect("cannot prove ensures stock.right.boards", invoke("check", provider, reject=True))

    # The guard is a conjunction. Independent clauses would force either
    # input alone to be sufficient. Long conjunctions have a bounded parser.
    provider.write_text(src.replace(" && ", "\n    ensures stock.left when "))
    expect("cannot prove ensures stock.left", invoke("check", provider, reject=True))
    provider.write_text(src.replace(GUARD, " && ".join([GUARD] * 32)))
    invoke("check", provider)
    provider.write_text(src.replace(GUARD, " && ".join([GUARD] * 33)))
    expect("more than 64 conditions", invoke("check", provider, reject=True))


def receipts(tmp):
    client = EX / "receipts.lor"
    worker = EX.parent / "quotas/worker.lorlib"
    paid = "Boards=2,Chips=4,Calls=2"
    expect("header spending proved", invoke("portable", client, 120, 25, 1, "--spends", paid))
    expect("portable suffix=[[17,17]] proved",
           invoke("portable", client, "--spends", paid, "--suffix", "17,17"))
    invoke("portable", client, 120, 24, 1, reject=True)
    expect("minimum cells=8 ", invoke("require", client, 85, 1, "--drops", "17,17", "--spends", paid))
    expect("minimum draw=85 ", invoke("funding", client, 8))
    expect("drops=[[17,17]]", invoke("relink", client, BOARDS, CHIPS))

    # The exact append is an independently checkable requirement on the
    # returned owner. Remove precisely this clause to repeat the weak control.
    append = "ensures job.left.sent == job.sent ++ [message]"
    original = worker.read_text()
    zero = tmp / "zero.lorlib"
    altered = original.replace("fill out message;", "fill out 0;")
    zero.write_text(altered)
    expect(f"cannot prove {append}", invoke("check", zero, reject=True))
    zero.write_text(altered.replace(append, append.replace("[message]", "[0]")))
    invoke("check", zero)
    expect(f"does not preserve {append}", invoke("check", zero, "--against", worker, reject=True))

    src = client.read_text().replace("../quotas/worker.lorlib", "worker.lorlib")
    path = tmp / client.name
    path.write_text(src)
    (tmp / BOARDS.name).write_text(BOARDS.read_text())
    other = tmp / worker.name
    other.write_text(original.replace(append, ""))
    zero.write_text(altered.replace(append, ""))
    assert invoke("interface", other, "--resources") == invoke("interface", zero, "--resources")
    invoke("check", worker, "--against", other)
    invoke("check", zero, "--against", other)
    invoke("check", path)
    expect("cannot prove suffix=", invoke("portable", path, "--suffix", "17,17", reject=True))
    expect("observed drops=[[0,0]]", invoke("relink", path, other, zero, reject=True))
    other.write_text(zero.read_text())
    invoke("portable", path, "--spends", paid)
    invoke("check", path, reject=True)

    # A correct returned log does not specify unrelated drops. Allow enough
    # startup work and storage for an extra empty buffer in both contracts.
    entry = "    ensures job.credit == allowance.balance"
    bill = "    budget steps s + 3 cells 2 * s + 1 frames 1 growth 0"
    other.write_text(original.replace(entry, bill + "\n" + entry))
    noise = tmp / "noise.lorlib"
    noise.write_text(other.read_text().replace("pack allowance out as job;",
                     "array spare; drop spare; pack allowance out as job;"))
    assert invoke("interface", other) == invoke("interface", noise)
    invoke("check", noise, "--against", other)
    path.write_text(src.replace("steps 120 cells 25", "steps 122 cells 26"))
    invoke("portable", path, "--spends", paid)
    invoke("check", path)
    expect("observed drops=[[],[17,17]]", invoke("relink", path, other, noise, reject=True))
    for provider in [other, noise]:
        path.write_text(path.read_text().replace("worker.lorlib", provider.name))
        invoke("portable", path, "--spends", paid, "--suffix", "17,17")
        expect("known suffix=[[17,17]]", invoke("portable", path, "--drops", "17,17", reject=True))
        invoke("verify", path, 122, 26, 1, "--suffix", "17,17", "--spends", paid)
        invoke("verify", path, 122, 26, 1, "--drops", "17,17", reject=provider == noise)
    path.write_text(src)

    initial = worker.read_text().replace("    ensures job.left.room >= job.room - 1\n", "")
    initial = initial.replace("    ensures job.right.room == job.room\n", "")
    for code, lower in [(initial, 1), (initial.replace("    ensures job.room == out.spare\n", ""), 0)]:
        other.write_text(code)
        expect("does not preserve ensures", invoke("check", other, "--against", worker, reject=True))
        invoke("check", worker, "--against", other)
        expect(f"Calls={lower}..2]", invoke("portable", path))
        expect("header spending unproved", invoke("portable", path))
        invoke("portable", path, "--spends", paid, reject=True)
        invoke("check", path)

    # Stopping and starting between receipts must transfer the remaining
    # room as well as the balance. The new calls cost two steps per kit.
    after = "match job { left {} right {} }"
    restart = after + " cancel(job) as (calls, out); call start(calls, out) as (job);"
    path.write_text(src.replace(after, restart).replace("steps 120", "steps 128"))
    other.write_text(worker.read_text())
    invoke("portable", path, 128, 25, 1, "--spends", paid)
    expect("minimum cells=8 ", invoke("require", path, 89, 1, "--drops", "17,17", "--spends", paid))
    other.write_text(worker.read_text().replace("    ensures out.spare == job.room\n", ""))
    expect("Calls=1..2]", invoke("portable", path))
    invoke("portable", path, "--spends", paid, reject=True)

    # Larger advertised bills must affect the client even when neither
    # body changes. Dispatch steps +8, transient cells +7, growth +1.
    def publish(file, name, price):
        lines = file.read_text().splitlines()
        at = next(i for i, line in enumerate(lines) if line.startswith(f"proc {name}("))
        lines.insert(at+1, f"    budget {price}")
        (tmp / file.name).write_text("\n".join(lines) + "\n")

    publish(BOARDS, "assemble", "steps s + 13 cells 2 * s + 5 frames 2 growth 0")
    publish(worker, "send", "steps s + 15 cells 2 * s + 8 frames 3 growth 2")
    path.write_text(src)
    expect("steps<=152 cells<=41 frames<=3", invoke("portable", path, 152, 41, 3, "--spends", paid))
    for smaller in [(151, 41, 3), (152, 40, 3), (152, 41, 2)]:
        invoke("portable", path, *smaller, reject=True)
    invoke("verify", path, 85, 8, 1, "--spends", paid, "--drops", "17,17")


def long_receipts(tmp):
    """Uncertainty about the worker can start at the first or last attempt."""
    source = (EX / "receipts.lor").read_text().replace("../quotas/worker.lorlib", "worker.lorlib")
    template = source[:source.index("pool ")] + "pool " + source[source.index("with ("):]
    (tmp / BOARDS.name).write_text(BOARDS.read_text())
    (tmp / "worker.lorlib").write_text((EX.parent / "quotas/worker.lorlib").read_text())
    path = tmp / "long.lor"
    for n, p, boards, chips in [(64, 0, 10000, 10000), (200, 100, 10000, 10000),
                                 (256, 0, 3, 5), (400, 398, 10000, 10000),
                                 (512, 511, 10000, 10000), (1000, 250, 600, 791)]:
        path.write_text(template.replace("repeat 4 {", f"repeat {n} {{")
                        .replace("repeat 2 {", f"repeat {p} {{")
                        .replace("boards = 3", f"boards = {boards}")
                        .replace("chips = 5", f"chips = {chips}")
                        .replace("calls = 4", f"calls = {n}"))
        k = min(n, boards, chips // 2)
        bill = 12 + 10*p + 22*n, 7 + 3*(p+n), 1
        paid = f"Boards={k},Chips={2*k},Calls="
        expect(paid + f"{p}..{k}]", invoke("portable", path, *bill))
        invoke("portable", path, "--spends", paid + str(k), reject=True)
        invoke("verify", path, *bill, "--spends", paid + str(k), "--drops", ",".join(["17"]*k))


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        inventories(Path(folder))
        substitution(Path(folder))
        receipts(Path(folder))
        long_receipts(Path(folder))
