"""A caller may reuse only the refund from the exit it actually received."""
from pathlib import Path
from tempfile import TemporaryDirectory

from source import ROOT, expect, invoke


EXPERIMENT = ROOT / "experiments/review/debits"
QUOTAS = ROOT / "examples/quotas"


def quoted(folder):
    """Grant 16 to offer. On refusal, spend at most 3 and reserve 13."""
    fast = folder / "fast.lorlib"
    slow = folder / "slow.lorlib"
    wrapper = folder / "attempt.lorlib"
    client = folder / "funded.lor"
    offer = (EXPERIMENT / fast.name).read_text()
    costly = (EXPERIMENT / slow.name).read_text()
    attempt = (EXPERIMENT / wrapper.name).read_text()
    client.write_text((EXPERIMENT / client.name).read_text())

    def promise(source, limit, path="out.right"):
        return source.replace("  ensures out.left",
                              f"  on {path} debit <= {limit}\n  ensures out.left")

    def budget(limit):
        return attempt.replace("  ensures",
                               f"  budget steps s + {limit} cells 2*s + 6 frames 2 growth 2\n  ensures")

    fast.write_text(offer)
    slow.write_text(costly)
    wrapper.write_text(attempt)
    invoke("check", slow, "--against", fast)
    expect("steps<=34", invoke("portable", client, reject=True))
    expect("relinked client", invoke("relink", client, fast, slow, reject=True))
    wrapper.write_text(budget(18))
    expect("cannot prove budget", invoke("check", wrapper, reject=True))

    fast.write_text(promise(offer, 3))
    expect("on out.right debit <= 3", invoke("interface", fast))
    expect("on out.right debit <= 3", invoke("interface", fast, "--resources"))
    expect("cannot prove procedure", invoke("check", slow, "--against", fast, reject=True))
    expect("steps<=21 cells<=7 frames<=2", invoke("portable", client, "--header"))
    for bit in (0, 1):
        client.write_text((EXPERIMENT / client.name).read_text().replace("out, 0", f"out, {bit}"))
        expect("published=[[17]]", invoke("portable", client, "--header"))
        expect("minimum draw=19", invoke("funding", client, 7))

    wrapper.write_text(budget(17))
    expect("cannot prove budget", invoke("check", wrapper, reject=True))
    wrapper.write_text(budget(18))
    # A valid though weaker guarantee cannot pay this continuation.
    slow.write_text(promise(costly, 14))
    invoke("check", slow)
    invoke("check", fast, "--against", slow)
    invoke("check", slow, "--against", fast, reject=True)
    base = folder / "base.lorlib"
    base.write_text(promise(offer, 4))
    invoke("check", fast, "--against", base)
    invoke("check", base, "--against", fast, reject=True)
    fast.write_text(base.read_text())
    expect("cannot prove budget", invoke("check", wrapper, reject=True))
    fast.write_text(promise(offer, 3))
    for bad in (promise(costly, 3), promise(offer, 2), promise(offer, 3, "out.left"),
                promise(offer, 14, "out.left")):
        slow.write_text(bad)
        expect("cannot prove budget", invoke("check", slow, reject=True))

    # Check a nested result at a second public call boundary. Its own
    # dispatch and argument add two ticks to the guaranteed three.
    nested = '''use "fast.lorlib";
proc wrap(array out, word w) returns ((array | (array | array)) out)
  on out.right.right debit <= 5 {
  call offer(out,w);
  match out {
    left { left out (array | array); }
    right { right out array; right out array; }
  }
}'''
    wrapper.write_text(nested)
    expect("on out.right.right debit <= 5", invoke("interface", wrapper))
    wrapper.write_text(nested.replace("<= 5", "<= 4"))
    invoke("check", wrapper, reject=True)

    # Limit claims to tags and keep the result labels unambiguous.
    clause = "on out.right debit <= 3"
    for text, error in [
        (clause + "\n  " + clause, "duplicate debit"),
        (clause.replace("right", "right.contents"), "expected an exit tag"),
        (clause.replace("out.", "missing."), "unknown procedure result"),
        (clause.replace("<= 3", "<= -1"), "nonnegative amount"),
        (clause.replace("<= 3", ">= 3"), "expected '<='"),
    ]:
        slow.write_text(fast.read_text().replace(clause, text))
        expect(error, invoke("check", slow, reject=True))


def failover(folder):
    """A genuine reservation includes a copy gate, even on refusal."""
    callee = folder / "worker.lorlib"
    caller = folder / "failover.lorlib"
    worker = (QUOTAS / callee.name).read_text()
    backup = (QUOTAS / caller.name).read_text()
    callee.write_text(worker)
    caller.write_text(backup)
    expect("on job.right debit <= 7", invoke("interface", caller))
    expect("steps<=33", invoke("price", caller, "failover", 12))
    caller.write_text(backup.replace("s + 21", "s + 20"))
    invoke("check", caller, reject=True)
    caller.write_text(backup)
    callee.write_text(worker.replace("debit <= 7", "debit <= 6"))
    invoke("check", callee, reject=True)
    callee.write_text(worker.replace("debit <= 7", "debit <= 8"))
    invoke("check", callee)
    invoke("check", caller, reject=True)


def tickets(folder):
    ticket = folder / "ticket.lorlib"
    body = (ROOT / "examples/batch/ticket.lorlib").read_text()
    text = body.replace("    ensures a.left.prefix",
                        "    on a.right debit <= 4\n    ensures a.left.prefix")
    ticket.write_text(text.replace("debit <= 4", "debit <= 3"))
    invoke("check", ticket, reject=True)
    ticket.write_text(text)
    expect("on a.right debit <= 4", invoke("interface", ticket))
    client = folder / "ticket.lor"
    for width, cells, expected in [
        (3, 1, "reserve 3 -> refused"),
        (3, 4, "reserve 3 -> ready"),
        (4, 4, "grant=5 work=5"),
    ]:
        client.write_text('''use "ticket.lorlib";
pool steps 100 cells 1 frames 2 {
  array a;
  call claim(a, WIDTH);
  match a {
    left { call release(a); }
    right {}
  }
  publish a;
}'''.replace("WIDTH", str(width)))
        trace = invoke("trace", client, 100, cells, 2)
        expect(expected, trace)
        expect("publish length=0", trace)
        if width > 3 and "reserve" in trace:
            raise AssertionError(trace)


def path_limit(folder):
    stress = folder / "stress.lorlib"
    body = ("proc stress(array a, word ready) returns ((array | array) a)\n"
            "  on a.right debit <= 1000 {\n"
            + "  if ready {} else {}\n" * 8 + "  right a array;\n}\n")
    stress.write_text(body)
    expect("cannot prove budget", invoke("check", stress, reject=True))
    stress.write_text(body.replace("on a.right debit <= 1000 ", ""))
    invoke("check", stress)


def main():
    with TemporaryDirectory() as tmp:
        quoted(Path(tmp))
        failover(Path(tmp))
        tickets(Path(tmp))
        path_limit(Path(tmp))
    print("Checked per-exit step debits, fallback funding and replacement")


if __name__ == "__main__":
    main()
