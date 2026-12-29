"""Provider checks at unknown balances. Compare composed fees with integer division."""

from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

from schedules import MAX, LORENZ, interval


def command(*args, denial=None):
    result = subprocess.run([LORENZ, *map(str, args)], capture_output=True, text=True, timeout=15)
    if denial:
        assert result.returncode == 1 and denial in result.stderr, (args, result)
        return result.stderr
    assert not result.returncode, (args, result.stderr)
    return result.stdout


def observations(n):
    arr = "array out"
    quota = "quota(Credits) c"
    pop = "if pop x = out {}"
    pay = "if split c 1 as f { spend f; } else {}"
    fee = pay.replace(" 1 as", " 4 as")
    append = "reserve out 1 { fill out 1; } else {}"
    hold = """if split c 4 as f {
      reserve out 1 { fill out 0; spend f; } else { merge f into c; }
    } else {}"""
    for name, owners, body, law in [
        ("push", arr, "push out 1;", f"out.length == out.length + {n}"),
        ("pop", arr, pop, f"out.length == out.length - {n}"),
        ("pop bound", arr, pop, f"out.length >= out.length - {n}"),
        ("unit fee", quota, pay, f"c.balance == c.balance - {n}"),
        ("remainder", quota, fee, f"c.balance <= c.balance - {4*n+3} + 3"),
        ("fee bound", quota, fee, f"c.balance >= c.balance - {4*n}"),
        ("append", arr, append, f"out.length <= out.length + {n}"),
        ("hold", quota + ", " + arr, hold, f"c.balance >= c.balance - {4*n}"),
    ]:
        yield name, f"export op; proc op({owners}) ensures {law} {{ repeat {n} {{ {body} }} }}"


def sweep(folder):
    counts = Counter()
    lib = folder / "op.lorlib"
    for n in [1, 2, 3, 4, 5, 8, 10, 16, 32, 50, 64, 100, 128, 200, 256, 400, 512, 700,
              1024, 2000, 2304, 2560]:
        for name, source in observations(n):
            lib.write_text(source)
            command("check", lib)
            counts[name] += 1
    return counts


def price(n, a):
    return f"""ensures c.balance >= c.balance - {n*a}
      ensures c.balance <= c.balance - {n*a+a-1} + {a-1}
      ensures c.balance <= c.balance"""


def batch(name, n, a):
    return f"""proc {name}(quota(Credits) c)
      {price(n, a)} {{
      repeat {n} {{ if split c {a} as f {{ spend f; }} else {{}} }}
    }}
    """


def contracts(folder, n, a, counts):
    whole = folder / "whole.lorlib"
    provider = folder / "parts.lorlib"
    wrapper = folder / "wrapper.lorlib"
    client = folder / "use.lor"
    control = folder / "false.lorlib"
    whole.write_text("export pay;\n" + batch("pay", n, a))
    command("check", whole)
    cut = n // 2
    provider.write_text("export firstPart, rest;\n" + batch("firstPart", cut, a)
                        + batch("rest", n - cut, a))
    wrapper.write_text(f"""use "parts.lorlib";
      export pay;
      proc pay(quota(Credits) c) {price(n, a)} {{
        call firstPart(c);
        call rest(c);
      }}""")
    command("check", wrapper)
    counts["pairs"] += 1

    # One charge too few is false on a full grant. A smaller residue
    # ceiling is false even when the first fee cannot be paid.
    controls = [(f">= c.balance - {n*a}", f">= c.balance - {n*a-1}")]
    if a > 1:
        controls.append((f"+ {a-1}", f"+ {a-2}"))
    for before, after in controls:
        assert before in whole.read_text()
        control.write_text(whole.read_text().replace(before, after))
        command("check", control, denial="cannot prove ensures")
        counts["false laws"] += 1

    amounts = {0, 1, a-1, a, a+1, n*a-1, n*a, n*a+1, n*a+a-1, n*a+a, MAX}
    for grant in sorted(amounts):
        true_charge = a * min(n, grant // a)
        predicted = min(n*a, max(0, grant-(a-1))), min(grant, n*a)
        assert predicted[0] <= true_charge <= predicted[1]
        for impl in [whole, wrapper]:
            client.write_text(f"""use "{impl.name}";
              pool with (quota(Credits) c = {grant}) {{ call pay(c); }}""")
            got = interval(command("portable", client), "Credits")
            assert got == predicted, (n, a, grant, impl.name, got, predicted)
            receipt = command("funding", client, 2)
            line = f"quota Credits peak={grant} net={true_charge} returned={grant-true_charge}"
            assert line in receipt.splitlines(), (n, a, grant, receipt)
            counts["clients"] += 1
            counts["exact" if got[0] == got[1] else "range"] += 1


if __name__ == "__main__":
    with TemporaryDirectory() as path:
        root = Path(path)
        print("Provider observations", dict(sweep(root)), flush=True)
        tally = Counter()
        for visits in (1, 2, 37, 200, 1025, 4096):
            for amount in (1, 2, 4, 19, 65537):
                contracts(root, visits, amount, tally)
        print("Fees and public composition", dict(tally))
