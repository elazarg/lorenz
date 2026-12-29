"""Conservation, pricing and delivery for user-named units of account."""

from dataclasses import dataclass
from itertools import permutations, product
from pathlib import Path
import random
from tempfile import TemporaryDirectory

from source import ROOT, expect, invoke

EX = ROOT / "examples/quotas"
MAX = (1 << 32) - 1


@dataclass(frozen=True)
class Request:
    amount: int
    consume: bool
    children: tuple = ()

    def render(self, owner, explicit):
        child = owner + "x"
        action = f"spend {child};" if self.consume else f"merge {child} into {owner};"
        work = " ".join(r.render(child, explicit) for r in self.children)
        if explicit:
            return (f"split {owner} {self.amount}; match {owner} {{ "
                    f"left {{ unpack {owner} as {owner} {child}; {work} {action} }} right {{}} }}")
        return f"if split {owner} {self.amount} as {child} {{ {work} {action} }} else {{}}"


class Model:
    """Direct balance arithmetic. A child returns its unspent units to the parent."""

    def __init__(self, grants):
        self.events = [f"quota {t} grant {n}" for t, n in grants.items()]
        self.peak = self.steps = len(grants)
        self.paid = dict.fromkeys(grants, 0)

    def request(self, tag, balance, request, live):
        n = request.amount
        event = f"quota {tag} split {n}"
        self.steps += 2  # evaluate the literal and compare
        if n > balance:
            self.events.append(f"{event} -> refused (short by {n - balance})")
            return balance
        self.events.append(event)
        self.peak = max(self.peak, live + 1)
        self.steps += 2  # allocate the share and close it
        share = n
        for child in request.children:
            share = self.request(tag, share, child, live + 1)
        if request.consume:
            self.events.append(f"quota {tag} spend {share}")
            self.paid[tag] += share
            return balance - n
        self.events.append(f"quota {tag} merge {share}")
        return balance - n + share

    def predict(self, grants, requests):
        balances = grants.copy()
        for tag, request in requests:
            balances[tag] = self.request(tag, balances[tag], request, len(grants))
        for tag, n in balances.items():
            assert self.paid[tag] + n == grants[tag]
            self.events.append(f"quota {tag} return {n}")
            self.steps += 1
        self.events.append(f"grant={self.steps} work={self.steps} cells={self.peak} frames=0")
        return "\n".join(self.events)


def compare_model(path, grants, requests, *, expand=False, boundaries=False):
    spec = ", ".join(f"quota({t}) q{t} = {n}" for t, n in grants.items())
    m = Model(grants)
    predicted = m.predict(grants, requests)
    for explicit in ([True, False] if expand else [False]):
        body = "\n".join(request.render("q" + t, explicit) for t, request in requests)
        path.write_text(f"pool with ({spec}) {{\n{body}\n}}\n")
        actual = invoke("trace", path, m.steps, m.peak, 0)
        assert predicted == actual, (path.read_text(), predicted, actual)
    if boundaries:
        invoke("trace", path, m.steps - 1, m.peak, 0, reject=True)
        invoke("trace", path, m.steps, m.peak - 1, 0, reject=True)
        csv = ",".join(f"{t}={n}" for t, n in m.paid.items())
        expect(f"minimum cells={m.peak} ", invoke("require", path, m.steps, 0, "--spends", csv))
        invoke("verify", path, m.steps, m.peak, 0, "--drops", "--spends", csv)
        lines = invoke("funding", path, m.peak).splitlines()
        assert lines[1:] == [
            f"quota {t} peak={amount} net={m.paid[t]} returned={amount-m.paid[t]}"
            for t, amount in grants.items()
        ], (path.read_text(), lines)


def model_cases(path):
    small = 0
    for grant, outer, inner, pay in product(range(4), range(5), range(5), [False, True]):
        tree = Request(outer, False, (Request(inner, pay),))
        compare_model(path, {"Calls": grant}, [("Calls", tree)], expand=True, boundaries=True)
        small += 1

    for grant, amount in [(0, MAX), (MAX, MAX), (MAX, MAX - 1), (MAX - 1, MAX)]:
        compare_model(path, {"Calls": grant}, [
            ("Calls", Request(amount, False, (Request(MAX - 1, True),))),
            ("Calls", Request(1, True))], expand=True, boundaries=True)

    seed = 20261229
    rng = random.Random(seed)

    def nested(depth):
        parts = tuple(nested(depth - 1) for _ in range(rng.randrange(3))) if depth else ()
        return Request(rng.randrange(8), rng.choice([False, True]), parts)

    for _ in range(64):
        grants = {t: rng.randrange(12) for t in ["Slots", "Bytes", "Calls"]}
        requests = [(rng.choice(list(grants)), nested(3)) for _ in range(6)]
        compare_model(path, grants, requests, expand=True, boundaries=True)
    print(f"Quotas: {small} small, 4 word-boundary and 64 seeded trees ({seed}), both syntaxes.")


class WorkerModel:
    """Model retry and paired sends with a work budget and live-cell count."""

    def __init__(self, cells):
        self.limit = cells
        self.work = self.draw = self.live = self.peak = self.depth = 0
        self.output = []
        self.capacity = self.balance = 0
        self.events = []

    def gate(self, steps, enter=0, release=0, refund=0):
        self.draw = max(self.draw, self.work + steps)
        self.work += steps - refund
        self.peak = max(self.peak, self.live + enter)
        self.live += enter - release

    def take(self, tag, n, available):
        event = f"quota {tag} split {n}"
        if n > available:
            self.gate(2)
            self.events.append(f"{event} -> refused (short by {n - available})")
            return False
        self.gate(3, enter=1)
        self.events.append(event)
        return True

    def close(self, tag, mode, n):
        self.gate(1, release=1)
        self.events.append(f"quota {tag} {mode} {n}")

    def send(self, message):
        self.gate(2)  # argument and dispatch
        if not self.take("Calls", 1, self.balance):
            return False
        length = len(self.output)
        room = self.capacity - length
        need = 0 if room else max(length + 1, 2 * self.capacity)
        copying = 0 if room else length
        short = self.live + need - self.limit
        if short > 0:
            self.gate(3 + copying, refund=1 + copying)
            self.events.append(f"reserve 1 -> refused (short by {short})")
            self.close("Calls", "merge", 1)
            return False
        self.gate(3 + copying, enter=need, release=self.capacity if need else 0)
        self.capacity = need or self.capacity
        self.events.append("reserve 1 -> ready")
        self.gate(1)  # the fill expression
        self.output.append(message)
        self.close("Calls", "spend", 1)
        self.balance -= 1
        return True

    def drop(self, words, cap):
        self.gate(1, release=1 + cap)
        data = ",".join(map(str, words))
        self.events.append(f"drop length={len(words)} capacity={cap} words=[{data}]")

    def predict(self, calls, slots, amount):
        self.events.extend([f"quota Calls grant {calls}", f"quota Slots grant {slots}"])
        self.gate(4, enter=4)  # grants and empty arrays
        self.gate(3, enter=1)  # cache[0]
        busy = self.take("Slots", 1, slots)
        if busy and self.take("Calls", amount, calls):
            self.gate(1)  # start
            self.depth = 1
            self.balance = amount
            delivered = self.send(17)
            self.drop([99], 1)
            if not delivered:
                self.send(17)
            self.send(23)
            self.gate(1)  # cancel
            self.close("Calls", "merge", self.balance)
            calls -= amount - self.balance
        else:
            self.drop([99], 1)
        if busy:
            self.close("Slots", "merge", 1)
        self.drop(self.output, self.capacity)
        self.close("Calls", "return", calls)
        self.close("Slots", "return", slots)
        assert self.live == 0
        self.events.append(f"grant={self.draw} work={self.work} cells={self.peak} frames={self.depth}")
        return "\n".join(self.events)


    def pair(self, calls, prepared, messages):
        self.balance = calls
        self.gate(2, enter=2)  # grant and empty log
        self.events.append(f"quota Calls grant {calls}")
        for n in range(prepared):
            self.gate(2)  # loop and expression
            if n == self.capacity:
                cap = max(1, 2 * self.capacity)
                self.gate(2 + n, enter=cap, release=self.capacity)
                self.capacity = cap
            else:
                self.gate(1)
        self.gate(4 * prepared)  # loop and trim
        self.gate(4)  # start, two arguments and wrapper dispatch
        self.depth = 2
        for message in messages:
            if not self.send(message):
                break
        self.gate(1)  # cancel
        self.drop(self.output, self.capacity)
        self.close("Calls", "return", self.balance)
        assert self.live == 0
        self.events.append(f"grant={self.draw} work={self.work} cells={self.peak} frames={self.depth}")
        return "\n".join(self.events)


def pairs(tmp):
    for name in ("worker.lorlib", "pair.lorlib"):
        (tmp / name).write_text((EX / name).read_text())
    client = EX / "pair.lor"
    invoke("check", client)
    expect("portable suffix=[[17,23]] proved",
           invoke("portable", client, "--suffix", "17,23", "--spends", "Calls=2", "--allow", "Calls=2"))
    for goal in [("--drops", "17,23"), ("--suffix", "23,17"), ("--suffix", "23"),
                 ("--suffix", "17", "23"), ("--suffix", "-", "17,23")]:
        expect("known suffix=[[17,23]]", invoke("portable", client, *goal, reject=True))
    expect("minimum cells=5 ", invoke("require", client, 46, 2, "--drops", "17,23", "--spends", "Calls=2"))
    src = client.read_text()
    template = src[:src.index("pool ")] + "pool " + src[src.index("with ("):]
    path = tmp / client.name
    messages = [(0, 0), (17, 23), (23, 17), (MAX, MAX), (MAX, 0)]
    accepted = denied = exact = ranges = 0
    for prepared, calls, words in product(range(4), [0, 1, 2, 3, MAX], messages):
        values = ", ".join(map(str, words))
        path.write_text(template.replace("repeat 2", f"repeat {prepared}")
                        .replace("credit = 2", f"credit = {calls}").replace("17, 23", values))
        lo, hi = min(prepared, calls, 2), min(2, calls)
        exact += lo == hi
        ranges += lo != hi
        fee = str(lo) if lo == hi else f"{lo}..{hi}"
        steps, peak = 33 + 10 * prepared, 9 + 3 * prepared
        report = invoke("portable", path, steps, peak, 2, "--spends", f"Calls={fee}")
        expect(f"steps<={steps} cells<={peak} frames<=2", report)
        expect(f"portable spending=[Calls={fee}]", report)
        # Only a single possible length fixes the returned array.
        for k in {lo, hi}:
            out = ",".join(map(str, words[:k])) or "-"
            reply = invoke("portable", path, steps, peak, 2, "--spends", f"Calls={fee}",
                           "--suffix", out, reject=lo != hi)
            expect("cannot prove suffix=" if lo != hi else "portable suffix=", reply)

        # Both the last possible growth and the largest preparation fit in
        # eight cells. Test every smaller size and ask for the infinite tail.
        minimum = 0
        for cells in range(9):
            model = WorkerModel(cells)
            predicted = model.pair(calls, prepared, words)
            if model.peak > cells:
                minimum = cells + 1
                invoke("trace", path, steps, cells, 2, reject=True)
                denied += 1
                continue
            actual = invoke("trace", path, model.draw, cells, 2)
            assert predicted == actual, (path.read_text(), cells, predicted, actual)
            accepted += 1
            if len(model.output) < hi:
                minimum = cells + 1
        assert minimum <= 8
        data = ",".join(map(str, words[:hi])) or "-"
        for flag in ("--drops", "--suffix"):
            expect(f"minimum cells={minimum} ",
                   invoke("require", path, steps, 2, flag, data, "--spends", f"Calls={hi}"))
    print(f"Message pairs: {accepted} exact traces, {denied} denials, "
          f"{exact} fixed charges and {ranges} ranges.")


def workers(tmp):
    (tmp / "worker.lorlib").write_text((EX / "worker.lorlib").read_text())
    path = tmp / "job.lor"
    template = (EX / "retry.lor").read_text()
    # Remove the fixed promise when varying the grants.
    template = template[:template.index("pool ")] + "pool " + template[template.index("with ("):]
    accepted = denied = 0
    for calls, slots, amount in product(range(4), range(2), range(4)):
        path.write_text(template.replace("calls = 5", f"calls = {calls}")
                        .replace("slots = 1", f"slots = {slots}")
                        .replace("calls 2 as", f"calls {amount} as"))
        for cells in [4, 5, 6, 7, 8, 9, 10, 256]:
            model = WorkerModel(cells)
            predicted = model.predict(calls, slots, amount)
            if model.peak > cells:
                invoke("trace", path, 1000, cells, 1, reject=True)
                denied += 1
                continue
            actual = invoke("trace", path, model.draw, cells, model.depth)
            assert predicted == actual, (path.read_text(), cells, predicted, actual)
            invoke("run", path, model.draw - 1, cells, model.depth, reject=True)
            accepted += 1
    print(f"Worker: {accepted} exact traces and {denied} denials over 32 grant and delegation cases.")


def reject_ownership(path):
    for body, error in [
        ("grant q 1;", "unknown pool command 'grant'"),
        ("settle q;", "unknown pool command 'settle'"),
        ("merge q into b;", "has type quota(Calls), expected quota(Bytes)"),
        ("merge q into q;", "two distinct quotas"),
        ("drop q;", "cannot drop quota"),
        ("set q = 100;", "expected word"),
        ("spend q;", "pool must return its grants"),
        ("spend b; word b = 0;", "expected quota(Bytes)"),
        ("split q 2;", "pool must return its grants"),
        ("if split q 3 as t { spend t; spend t; } else {}", "consumed owner 't'"),
        ("if split q 1 as t { merge t into q; spend t; } else {}", "consumed owner 't'"),
        ("if split q 1 as t { spend t; } else { spend t; }", "consumed owner 't'"),
        ("if split q 1 as b {} else {}", "already live"),
        ("if split q 1 as t {} else {}", "different live owners"),
        ("if split q 1 as t { spend t; }", "unexpected end of input"),
        ("array a; spend a;", "expected a quota"),
        ("if split b 2 as t { merge t into q; } else {}", "expected quota(Calls)"),
        ("pack q b as job; spend q;", "consumed owner 'q'"),
    ]:
        path.write_text("pool with (quota(Calls) q = 2, quota(Bytes) b = 2) { " + body + " }")
        expect(error, invoke("check", path, reject=True))

    for header, error in [
        ("(quota(A) a = 1, quota(A) b = 2)", "duplicate quota 'A'"),
        ("(quota(A) a = 1, quota(B) a = 2)", "already live"),
        ("(quota(A) a = 4294967296)", "expected 32-bit grant"),
        ("(quota(A) a = -1)", "expected 32-bit grant"),
        ("(quota(A) a = 1 + 2)", "expected ','"),
        ("()", "expected 'quota'"),
    ]:
        path.write_text(f"pool with {header} {{}}")
        expect(error, invoke("check", path, reject=True))

    path.write_text("proc mint(quota(A) a) { grant a 1; }")
    expect("unknown pool command 'grant'", invoke("check", path, reject=True))
    path.write_text("proc mint() returns (quota(A) a) { word a = 5; }")
    expect("expected quota(A)", invoke("check", path, reject=True))

    # Branch entry and grant counts must respect the existing elaboration limits.
    grants = [f"quota(R{i}) q{i} = {i}" for i in range(65)]
    path.write_text(f"pool with ({', '.join(grants)}) {{}}")
    expect("more than 64 quota grants", invoke("check", path, reject=True))
    head = f"pool with ({', '.join(grants[:64])}) {{"
    path.write_text(head + "}")
    invoke("verify", path, 128, 64, 0, "--spends", ",".join(f"R{i}=0" for i in range(64)))
    path.write_text(head + "".join(f"array a{i};" for i in range(64)) +
                    "if split q0 1 as t { spend t; } else {} }")
    expect("pool exceeds 128 live owners", invoke("check", path, reject=True))


def contracts(tmp):
    baseline = tmp / "original.lorlib"
    other = tmp / "other.lorlib"
    baseline.write_text("proc worker(saved balance) { set balance = balance; }")
    other.write_text("proc worker(saved balance) { set balance = 100; }")
    # Owning the cell does not constrain changes to a saved word.
    invoke("check", other, "--against", baseline)
    client = tmp / "saved.lor"
    client.write_text("""use "other.lorlib";
        pool {
          word balance = 2;
          call worker(balance);
          array receipt;
          push receipt balance;
          drop receipt;
          drop balance;
        }""")
    expect("words=[100]", invoke("trace", client, 11, 3, 1))

    # The refusal of a one-unit debit implies zero. A wrapper needs
    # the exported guard even though the provider's body is known.
    spec = """(quota(Calls) q, array xs) returns (quota(Calls) q, (array | array) xs)"""
    laws = """
        ensures q.balance == q.balance - 1
        ensures xs.left when q.balance >= 1
        ensures xs.right when q.balance <= 0
        ensures xs.left.length == xs.length + 1
        ensures xs.right.contents == xs.contents"""
    src = f"""proc meter{spec}
        budget steps s + 10 cells 2 * s + 3 frames 1 growth 1{laws} {{
      if split q 1 as fee {{
        spend fee;
        push xs 15;
        left xs array;
      }} else {{ right xs array; }}
    }}
    proc outer{spec}{laws} {{ call meter(q,xs); }}"""
    baseline.write_text(src)
    expect("steps<=s+(11) cells<=2*s+3 frames<=2", invoke("interface", baseline))
    for old, new, reason in [
        ("s + 10", "s + 9", "cannot prove budget for 'meter'"),
        ("ensures xs.left when q.balance >= 1", "", "in 'outer', cannot prove ensures xs.left"),
        ("q 1 as fee", "q 2 as fee", "in 'meter', cannot prove ensures q.balance"),
        ("spend fee;", "merge fee into q;", "cannot prove ensures q.balance <="),
    ]:
        other.write_text(src.replace(old, new, 1))
        expect(reason, invoke("check", other, reject=True))
    other.write_text(src.replace("s + 10", "s + 11"))
    invoke("check", other)
    expect("signature and bounds", invoke("check", other, "--against", baseline, reject=True))

    restore = """proc lend(quota(Slots) q) ensures q.balance == q.balance {
      if split q 1 as t { merge t into q; } else {}
    }
    proc dynamic(quota(Slots) q, word n) ensures q.balance == q.balance {
      if split q n as t { merge t into q; } else {}
    }
    proc backward(quota(Slots) q, word n) ensures q.balance == q.balance {
      split q n;
      match q { left { unpack q as rest q; merge rest into q; } right {} }
    }"""
    other.write_text(restore)
    invoke("check", other)
    # A changed portion no longer discharges the original debit.
    other.write_text(restore.replace("q n as t {", "q n as t { if split t 1 as fee { spend fee; } else {}"))
    expect("in 'dynamic', cannot prove ensures q.balance >=", invoke("check", other, reject=True))


def balance_words(tmp):
    """Natural transfers and the one word used to request a share."""
    direct, client = tmp / "take.lor", tmp / "exhaust.lor"
    library = tmp / "empty.lorlib"
    header = "export empty; proc empty(quota(A) q) ensures q.balance == 0"
    take = "if split q q.balance as part { spend part; } else {}"
    # A standalone implementation must even handle a natural input of 2^32.
    library.write_text(header + " { " + take + " }")
    expect("cannot prove ensures q.balance <= 0", invoke("check", library, reject=True))
    library.write_text(header + """ {
      split q 0;
      match q { left { unpack q as rest q; spend rest; } right {} }
    }""")
    invoke("check", library)
    for grant in [0, 1, (1 << 31) - 1, 1 << 31, MAX - 1, MAX]:
        start = f"pool with (quota(A) q = {grant})"
        direct.write_text(start + " { " + take + " }")
        client.write_text('use "empty.lorlib"; ' + start + " { call empty(q); }")
        for file in [direct, client]:
            invoke("portable", file, "--allow", f"A={grant}", "--spends", f"A={grant}")
        expect("same drops and spending", invoke("compare", direct, client, 2))

    # Reassemble the largest grant from behind a seal. An arithmetic
    # operation can wrap even though the read itself cannot truncate.
    source = """linear Vault = quota(A);
    proc reunite(quota(A) q) {
      if split q 0x80000000 as part {
        seal part as Vault;
        open part;
        merge part into q;
      } else {}
    }
    pool with (quota(A) owner = 0xffffffff, quota(B) b = 8) {
      call reunite(owner);
      array log;
      push log owner.balance;
      if split owner (owner.balance + 1) as zero { spend zero; } else {}
      if split owner owner.balance as all { spend all; } else {}
      push log owner.balance;
      drop log;
    }"""
    client.write_text(source)
    expect(f"A=0..{MAX},B=0", invoke("portable", client))
    client.write_text(source.replace("q) {", "q) ensures q.balance == q.balance {"))
    invoke("portable", client, "--spends", f"A={MAX},B=0")
    invoke("verify", client, 28, 6, 1, "--drops", f"{MAX},0", "--spends", f"A={MAX},B=0")
    log = invoke("trace", client, 28, 6, 1)
    expect(f"quota A spend 0\nquota A split {MAX}\nquota A spend {MAX}", log)


def spending(tmp):
    p = tmp / "pool.lor"
    q = tmp / "second.lor"
    p.write_text("""pool with (quota(Calls) q = 3) {
      repeat 4 { if split q 1 as fee { spend fee; } else {} }
    }""")
    log = invoke("trace", p, 20, 2, 0)
    assert log.count("spend 1") == 3
    expect("split 1 -> refused (short by 1)", log)
    expect("return 0", log)
    invoke("verify", p, 20, 2, 0, "--spends", "Calls=3", "--drops")

    # A scalar expression can wrap. Transferring the complete balance cannot.
    p.write_text("""pool with (quota(Calls) q = 0xffffffff) {
      array xs;
      if split q (q.balance + 1) as zero { spend zero; } else {}
      push xs q.balance;
      if split q q.balance as all { spend all; } else {}
      push xs q.balance;
      drop xs;
    }""")
    log = invoke("trace", p, 21, 5, 0)
    expect("quota Calls spend 0", log)
    invoke("verify", p, 21, 5, 0, "--drops", f"{MAX},0", "--spends", f"Calls={MAX}")

    # A zero grant is observable. Order, subdivision and owner spelling are immaterial.
    p.write_text("pool with (quota(A) a = 2, quota(Z) z = 0) { if split a 2 as f { spend f; } else {} }")
    q.write_text("""pool with (quota(Z) z = 0, quota(A) x = 2) {
      repeat 2 { if split x 1 as t { spend t; } else {} }
    }""")
    expect("same drops and spending", invoke("compare", p, q, 3))
    invoke("verify", p, 8, 3, 0, "--spends", "Z=0,A=2")
    invoke("verify", p, 8, 3, 0, "--spends", "Z=0")
    expect("expected spends=[Absent=0]", invoke("verify", p, 8, 3, 0, "--spends", "Absent=0", reject=True))
    q.write_text("pool with (quota(A) a = 2) { if split a 2 as f { spend f; } else {} }")
    expect("spends=[A=2,Z=0]", invoke("compare", p, q, 3, reject=True))

    for args in [[], ["0=0"], ["A"], ["A=-1"], ["A=0,"], [f"A={MAX+1}"],
                 ["A=2,A=2"], ["A=2", "--spends", "Z=0"]]:
        invoke("verify", p, 8, 3, 0, "--spends", *args, reject=True)
    src = """pool steps 9 cells 2 frames 0 spends (Calls = 1) with (quota(Calls) q = 2) {
      draw 6;
      if split q 1 as f { spend f; } else {}
    }"""
    p.write_text(src)
    expect("verified steps=6", invoke("check", p))
    for old, new, reason in [
        ("Calls = 1", "Calls = 1, Calls = 1", "duplicate spending claim"),
        ("Calls = 1", f"Calls = {MAX+1}", "expected 32-bit spend"),
        ("Calls = 1", "Calls = 0", "expected spends=[Calls=0]"),
        ("draw 6", "draw 5", "need 6 steps"),
        ("draw 6", "draw 10", "draw exceeds pool steps"),
    ]:
        p.write_text(src.replace(old, new))
        expect(reason, invoke("check", p, reject=True))

    # The new syntax keeps existing identifiers in use.
    p.write_text("linear quota = saved; proc normal(quota q) {}")
    invoke("check", p)
    p.write_text("pool { word split = 1; if split { set split = 2; } else {} drop split; }")
    invoke("check", p)


def examples(tmp):
    divide = EX / "divide.lor"
    expect("verified steps=26 cells>=6 frames=1", invoke("check", divide))
    expect("quota Calls peak=4 net=1 returned=3\nquota Bytes peak=10 net=0 returned=10",
           invoke("funding", divide))
    expect("quota Bytes split 12 -> refused (short by 2)", invoke("trace", divide))
    invoke("verify", divide, 26, 6, 1, "10", "--spends", "Bytes=0,Calls=1")
    delegate = EX / "delegate.lor"
    process, idle = EX / "process.lorlib", EX / "idle.lorlib"
    expect("steps<=11 cells<=3 frames<=1", invoke("portable", delegate))
    expect("quota Calls peak=5 net=1 returned=4", invoke("funding", delegate, "--allow", "Calls=9"))
    invoke("check", idle, "--against", process)
    invoke("relink", delegate, process, process)
    expect("expected spends=[Calls=1], observed spends=[Calls=0]",
           invoke("relink", delegate, process, idle, reject=True))
    (tmp / "idle.lorlib").write_text(idle.read_text())
    control = tmp / "idle.lor"
    control.write_text(delegate.read_text().replace("process.lorlib", "idle.lorlib")
                       .replace(" spends (Calls = 1)", ""))
    invoke("verify", control, 11, 3, 1, "--drops")
    expect("left drops=[] spends=[Calls=1] right drops=[] spends=[Calls=0]",
           invoke("compare", delegate, control, 3, reject=True))

    retry = EX / "retry.lor"
    next_call = invoke("next", EX / "worker.lorlib", "Worker", 1)
    expect("steps<=12 cells<=6 frames<=1 output_size<=2", next_call)
    expect("cancel stop(Worker job) returns (quota(Calls) unused, array out)", next_call)
    expect("steps<=56 cells<=16 frames<=1", invoke("check", retry))
    expect("steps<=59 cells<=18 frames<=1", invoke("portable", retry, 59, 18, 1))
    for b in [(58, 18, 1), (59, 17, 1), (59, 18, 0)]:
        invoke("portable", retry, *b, reject=True)
    table = invoke("explore", retry, 0)
    for cells, net in [(8, 1), (9, 2)]:
        bill = invoke("funding", retry, cells)
        expect(f"quota Calls peak=5 net={net} returned={5-net}", bill)
        expect("quota Slots peak=1 net=0 returned=1", bill)
    expect("cells=0..7 need 8 cells", table)
    expect("cells=8..8 draw=47 work=47 peak=8 frames=1 drops=[[99],[17]] spends=[Calls=1,Slots=0]", table)
    expect("cells=9..inf draw=42 work=42 peak=9 frames=1 drops=[[99],[17,23]] spends=[Calls=2,Slots=0]", table)
    expect("minimum cells=8 ", invoke("require", retry, 47, 1, "--spends", "Slots=0"))
    expect("minimum cells=9 ", invoke("require", retry, 42, 1, "--drops", 99, "17,23",
                                      "--spends", "Calls=2,Slots=0"))
    expect("no sufficient minimum", invoke("require", retry, 47, 1, "--spends", "Calls=1", reject=True))
    expect("at 9 cells", invoke("verify", retry, 47, 8, 1, "--spends", "Calls=1", reject=True))
    expect("need 1 frame", invoke("run", retry, 42, 9, 0, reject=True))


def allowances(tmp):
    """A caller can cap access even when the pool's own promise still holds."""
    process, idle = EX / "process.lorlib", EX / "idle.lorlib"
    base = EX / "delegate.lor"
    six = tmp / "six.lor"
    (tmp / "process.lorlib").write_text(process.read_text())
    six.write_text(base.read_text().replace("budget = 5", "budget = 6"))
    invoke("check", six)
    expect("same drops and spending", invoke("compare", base, six, 3))
    expect("requests 6, caller allows 5",
           invoke("compare", base, six, 3, "--allow", "Calls=5", reject=True))
    invoke("compare", six, base, 3, "--allow", "Calls=6")
    for args in [
        ("check", base), ("portable", base), ("trace", base), ("run", base),
        ("verify", base), ("require", base, 11, 1), ("funding", base),
        ("explore", base, 0), ("compare", base, six, 3),
        ("relink", base, process, process),
    ]:
        expect("requests 5, caller allows 4",
               invoke(*args, "--allow", "Calls=4", reject=True))
        invoke(*args, "--allow", "Extra=0,Calls=6")
    expect("requests 5", invoke("relink", base, process, idle, "--allow", "Calls=4", reject=True))
    expect("expected spends=[Calls=1]",
           invoke("relink", base, process, idle, "--allow", "Calls=5", reject=True))
    invoke("verify", base, "--allow", "Calls=5", 11, 3, 1, "--spends", "Calls=1", "--drops")
    invoke("require", base, 11, 1, "--spends", "Calls=1", "--allow", "Calls=5")
    invoke("portable", EX / "exact.lor", "--spends", "Calls=1", "--allow", "Calls=5")
    for opt in ["-", "calls=5", "Other=5"]:
        expect("absent from the caller's allowance", invoke("trace", base, "--allow", opt, reject=True))
    none = tmp / "nothing.lor"
    none.write_text("pool {}")
    invoke("trace", none, 0, 0, 0, "--allow", "-")
    none.write_text("pool with (quota(A) a = 0) {}")
    expect("absent", invoke("check", none, "--allow", "-", reject=True))
    invoke("check", none, "--allow", "A=0")
    none.write_text(f"pool with (quota(A) a = {MAX}, quota(B) b = 0) {{}}")
    invoke("check", none, "--allow", f"B=0,A={MAX}")
    expect("requests", invoke("check", none, "--allow", f"B=0,A={MAX-1}", reject=True))
    expect("absent", invoke("check", none, "--allow", f"A={MAX}", reject=True))
    for args in [[], ["Calls=5,Calls=4"], ["Calls=5", "--allow", "Calls=5"], ["Calls=-1"],
                 ["=5"], ["Calls"], [f"Calls={MAX+1}"], ["Calls=5,"], ["Calls=5=6"],
                 [",".join(f"Q{i}=0" for i in range(65))]]:
        invoke("check", base, "--allow", *args, reject=True)
    invoke("check", process, "--allow", "-", reject=True)
    invoke("check", idle, "--against", process, "--allow", "-", reject=True)


def portable_conservation(tmp):
    # A fee after an opaque call consumes the last unit if the callee left it.
    client = tmp / "last.lor"
    relay = """proc relay(quota(Calls) q) {}
    pool with (quota(Calls) q = 1) { call relay(q);
    """
    fee = "if split q 1 as tip { spend tip; } else {}"
    client.write_text(relay + "}")
    expect("Calls=0..1", invoke("portable", client))
    client.write_text(relay + fee + "}")
    expect("portable spending=[Calls=1]", invoke("portable", client, "--spends", "Calls=1"))

    # Two Calls owners may be merged, including inside a sealed representation.
    join = """linear Wallet = (quota(Calls), quota(Calls));
    proc combine(Wallet both) returns (quota(Calls) leftOver) {
      open both; unpack both as leftOver rest; merge rest into leftOver;
    }
    pool with (quota(Calls) q = 4) {
      if split q 2 as part {
        pack q part as both; seal both as Wallet; call combine(both) as (q);
      } else {}
    """
    client.write_text(join + "}")
    expect("Calls=0..4", invoke("portable", client))
    invoke("portable", client, "--spends", "Calls=1..4", reject=True)
    client.write_text(join + fee + "}")
    expect("Calls=1..4", invoke("portable", client, "--spends", "Calls=1..4"))

    # Both ends of the interval are reached by conforming substitutes.
    spec = tmp / "meter.lorlib"
    body = """export poll;
    proc poll(quota(Calls) q, array out) returns (quota(Calls) q, array out)
      budget steps s + 12 cells 2*s + 4 frames 1 growth 1
      ensures q.balance >= q.balance - 2 {
      if split q 1 as fee { spend fee; push out 1; } else {}
    }"""
    spec.write_text(body)
    client.write_text("""use "meter.lorlib";
    pool with (quota(Calls) q = 9) {
      array out;
      repeat 3 {
        if split q 2 as part {
          call poll(part, out) as (part, out);
          merge part into q;
        } else {}
      }
      if split q 1 as tip { spend tip; } else {}
      drop out;
    }""")
    expect("Calls=1..7", invoke("portable", client, 59, 13, 1, "--spends", "Calls=1..7"))
    for limits in ["2..7", "1..6"]:
        invoke("portable", client, 59, 13, 1, "--spends", f"Calls={limits}", reject=True)
    invoke("verify", client, 59, 13, 1, "--spends", "Calls=4")
    candidate = tmp / "other.lorlib"
    swapped = tmp / "swapped.lor"
    swapped.write_text(client.read_text().replace("meter.lorlib", "other.lorlib"))
    for amount in [0, 2]:
        candidate.write_text(body.replace("q 1 as", f"q {amount} as"))
        invoke("check", candidate, "--against", spec)
        invoke("verify", swapped, 59, 13, 1, "--spends", f"Calls={1 + 3 * amount}")


def portable(tmp):
    base = EX / "delegate.lor"
    exact = EX / "exact.lor"
    result = invoke("portable", exact, "--spends", "Calls=1")
    expect("portable spending=[Calls=1]", result)
    expect("header spending proved", result)
    hint = "header spending unproved (require with --spends Calls=1)"
    expect(hint, invoke("portable", base))
    expect(hint, invoke("portable", base, "--spends", "Calls=0..2"))
    missing = tmp / "ungiven.lor"
    missing.write_text("pool steps 0 cells 0 frames 0 spends (NoneGiven = 0) {}")
    expect("header spending unproved (require with --spends NoneGiven=0)", invoke("portable", missing))
    invoke("portable", missing, "--spends", "NoneGiven=0", reject=True)
    expect("does not preserve ensures",
           invoke("check", EX / "idle.lorlib", "--against", EX / "exact.lorlib", reject=True))
    expect("cannot prove spends=[Calls=1]",
           invoke("portable", base, "--spends", "Calls=1", reject=True))
    expect("portable spending=[Calls=1,Bytes=0]",
           invoke("portable", EX / "divide.lor", 30, 11, 1, "--spends", "Bytes=0,Calls=1"))
    expect("portable spending=[Calls=0..2,Slots=0]",
           invoke("portable", EX / "retry.lor", 59, 20, 1, "--spends", "Slots=0"))

    (tmp / "process.lorlib").write_text((EX / "process.lorlib").read_text())
    provider = tmp / "choice.lorlib"
    client = tmp / "choice.lor"
    client.write_text(base.read_text().replace("process.lorlib", "choice.lorlib"))
    # These three providers have different private debits and one shared price.
    weak = (tmp / "process.lorlib").read_text()
    for source, paid in [((EX / "idle.lorlib").read_text(), 0), (weak, 1),
                         (weak.replace("q 1 as", "q 2 as"), 2)]:
        provider.write_text(source)
        invoke("check", provider, "--against", tmp / "process.lorlib")
        expect("portable spending=[Calls=0..2]", invoke("portable", client))
        invoke("verify", client, 11, 3, 1, "--spends", f"Calls={paid}")
    strong = (EX / "exact.lorlib").read_text()
    for direction, interval in [(">=", "0..1"), ("<=", "1..2")]:
        provider.write_text(strong.replace("==", direction))
        expect(f"portable spending=[Calls={interval}]", invoke("portable", client))

    # A weaker price contract can be strengthened without changing the client.
    provider.write_text(strong)
    invoke("relink", base, EX / "process.lorlib", provider)
    invoke("portable", client, "--spends", "Calls=1")
    invoke("portable", client, "--spends", "Missing=0", reject=True)
    client.write_text("""pool with (quota(Calls) q = 5, quota(Pages) r = 8) {
      array a;
      push a 10;
      if len(a) == 1 {
        if split q select(q.balance, len(a) + 1, 5) as t { spend t; } else {}
      } else {}
      issue a 2;
      match a {
        left {
          if split r a.width as charge { spend charge; } else {}
          cancel a;
        } right {}
      }
      drop a;
    }""")
    expect("portable spending=[Calls=2,Pages=2]", invoke("portable", client, "--spends", "Calls=2"))
    invoke("verify", client, 36, 14, 0, "--spends", "Calls=2,Pages=2")
    invoke("portable", client, "--spends", "Pages=2")
    invoke("portable", client, "--spends", "Pages=0..1", reject=True)


def compare_reports(tmp):
    """Vary order, subdivision and unused funds without changing the result."""
    base, other = tmp / "left.lor", tmp / "right.lor"
    names = ["Z", "Z0", "A", "a"]
    totals = dict(zip(names, [0, 4, 2, 3]))

    def pool(tags, parts, extra):
        grants = ", ".join(f"quota({k}) q{k} = {totals[k]+extra}" for k in tags)
        body = []
        for k in reversed(tags):
            for n in parts(totals[k]):
                body.append(f"if split q{k} {n} as part {{ spend part; }} else {{}}")
        return "pool with (" + grants + ") { " + " ".join(body) + " }"

    base.write_text(pool(names, lambda n: [n], 0))
    for order in permutations(names):
        other.write_text(pool(order, lambda n: [1] * n, 1))
        expect("same drops and spending", invoke("compare", base, other, 5))
        # A single changed debit must produce a conflict, however late in the table.
        changed = order[-1]
        src = other.read_text().replace(" { ", " { " +
                  f"if split q{changed} 1 as part {{ spend part; }} else {{}} ", 1)
        other.write_text(src)
        diff = invoke("compare", base, other, 5, reject=True)
        expect("at 5 cells", diff)
        expect(f"{changed}={totals[changed]+1}", diff)


def spending_ranges(tmp):
    retry = EX / "retry.lor"
    bounds = "Calls=1..2,Slots=0"
    expect("minimum cells=8 ", invoke("require", retry, 47, 1, "--spends", bounds))
    invoke("verify", retry, 47, 8, 1, "99", "--spends", bounds, "--allow", "Calls=5,Slots=1")
    expect("portable spending=[Calls=0..2,Slots=0]",
           invoke("portable", retry, 59, 18, 1, "--spends", bounds, reject=True))
    invoke("portable", retry, 59, 18, 1, "--spends", "Calls=0..2,Slots=0")
    # Test containment, not just overlap. Actual receipts still retain exact debits.
    for lo in range(4):
        for hi in range(lo, 4):
            claim = f"Calls={lo}..{hi}"
            for mode, cells, actual_lo in [("portable", 20, 0), ("verify", 8, 1), ("verify", 9, 2)]:
                fits = lo <= actual_lo and hi >= 2
                invoke(mode, retry, 59, cells, 1, "--spends", claim, reject=not fits)
            possible = lo <= 2 <= hi
            result = invoke("require", retry, 47, 1, "--spends", claim, reject=not possible)
            expect(f"minimum cells={8 if lo <= 1 else 9} " if possible else "no sufficient minimum", result)

    delegate = EX / "delegate.lor"
    process, idle = EX / "process.lorlib", EX / "idle.lorlib"
    (tmp / process.name).write_text(process.read_text())
    p = tmp / "range.lor"
    for text in ["0..1", "0..0xffffffff", "1 .. 1", "1..2"]:
        p.write_text(delegate.read_text().replace("Calls = 1", f"Calls = {text}"))
        invoke("check", p)
        invoke("relink", p, tmp / process.name, idle, reject=text.startswith("1"))
    for spec in ["1..", "..2", "1..2..3", "1...2", "-1..3", "2..1", f"0..{MAX + 1}"]:
        p.write_text(delegate.read_text().replace("Calls = 1", f"Calls = {spec}"))
        invoke("check", p, reject=True)
        invoke("verify", delegate, 11, 3, 1, "--spends", "Calls=" + spec, reject=True)
    for mode in ["portable", "verify"]:
        invoke(mode, delegate, 11, 3, 1, "--spends", f"Missing=0..{MAX}", reject=True)
    invoke("check", delegate, "--allow", "Calls=0..5", reject=True)
    invoke("portable", delegate, "--spends", f"Calls=0..{MAX}")
    expect("empty spending range 2..1", invoke("portable", delegate, "--spends", "Calls=2..1",
                                                reject=True))


def scoped_requests(tmp):
    """Charge one unit per write, refund on refusal. Check both choices independently."""
    original = EX / "charge.lor"
    candidate = tmp / "charge.lor"
    rows = """no uniform budget for cells>=0
cells=0..2 need 3 cells
cells=3..3 draw=54 work=54 peak=3 frames=1 drops=[[]] spends=[Fuel=0]
cells=4..5 draw=56 work=56 peak=4 frames=1 drops=[[2]] spends=[Fuel=1]
cells=6..8 draw=59 work=59 peak=6 frames=1 drops=[[2,1]] spends=[Fuel=2]
cells=9..inf draw=53 work=53 peak=9 frames=1 drops=[[2,1,0]] spends=[Fuel=3]"""
    assert invoke("explore", original, 0) == rows
    expect("verified steps=59 cells>=3", invoke("check", original))
    expect("minimum cells=9 ", invoke("require", original, 59, 1, "--spends", "Fuel=3"))
    expect("minimum cells=4 ", invoke("require", original, 59, 1, "--spends", "Fuel=1..3"))
    for deferred, expanded in product([False, True], repeat=2):
        write = "fill out q.balance; spend fee;"
        refund = "merge fee into q;"
        width = "out amount upto 1"
        if deferred:
            store = f"issue {width}; match out {{ left {{ {write} }} right {{ {refund} }} }}"
        else:
            store = f"reserve {width} {{ {write} }} else {{ {refund} }}"
        if expanded:
            body = ("split q amount; match q { left { unpack q as q fee; "
                    + store + " } right {} }")
        else:
            body = f"if split q amount as fee {{ {store} }} else {{}}"
        template = f"""proc charge(quota(Fuel) q, array out, word amount) {{ {body} }}
        pool with (quota(Fuel) q = 3) {{
          array out; repeat 5 {{ call charge(q, out, AMOUNT); }} drop out;
        }}"""
        for amount, cells, steps in [(1, 3, 54), (1, 4, 56), (1, 6, 59), (1, 9, 53),
                                     (0, 5, 100), (2, 5, 100), (4, 5, 100)]:
            candidate.write_text(template.replace("AMOUNT", str(amount)))
            log = invoke("trace", candidate, steps, cells, 1)
            if amount == 1:
                assert log == invoke("trace", original, steps, cells, 1)
                invoke("trace", candidate, steps - 1, cells, 1, reject=True)
            else:
                expect("quota Fuel return 3", log)
                event = {0: "spend 0", 2: "merge 2", 4: "split 4 -> refused"}[amount]
                assert log.count("quota Fuel " + event) == 5, log
                assert log.count("reserve ") == (5 if amount == 0 else 0), log
        candidate.write_text(template.replace("AMOUNT", "1"))
        assert invoke("explore", candidate, 0) == rows
        expect("same drops and spending for cells>=3", invoke("compare", original, candidate, 3))
        invoke("portable", candidate, 74, 18, 1, "--spends", "Fuel=0..3")
        invoke("portable", candidate, 74, 17, 1, reject=True)
        invoke("trace", candidate, 59, 2, 1, reject=True)

    # Both arms can produce a new result. Extra cells may fund the reservation
    # without funding the saved word that follows.
    candidate.write_text("""pool {
      array a;
      reserve a 3 { cancel a; word ok=1; } else { word ok=0; }
      push a ok; drop ok; drop a;
    }""")
    expect("words=[0]", invoke("trace", candidate, 11, 3, 0))
    invoke("trace", candidate, 11, 4, 0, reject=True)
    expect("words=[1]", invoke("trace", candidate, 10, 5, 0))

    for body, reason in [
        ("reserve a 1 {} else {} drop a;", "pending"),
        ("reserve a 1 { cancel a; drop a; } else { drop a; }", "must restore 'a'"),
        ("if split q 1 as fee { reserve a 1 { fill a 7; spend fee; } else {} } else {} drop a;",
         "different live owners"),
    ]:
        candidate.write_text("pool with (quota(Fuel) q = 0) { array a; " + body + " }")
        expect(reason, invoke("check", candidate, reject=True))


def word_budget(tmp):
    """An expression's shape should not change the cost of constant folding."""
    client = tmp / "fold.lor"

    def balanced(terms):
        if len(terms) == 1:
            return terms[0]
        half = len(terms) // 2
        return f"({balanced(terms[:half])} + {balanced(terms[half:])})"

    def check(expr, interval, paid, draw):
        client.write_text(f"""fn identity(word x) returns word steps infer {{ return x; }}
        pool with (quota(Fuel) q = 5) {{
          if split q ({expr}) as t {{ spend t; }} else {{}}
        }}""")
        expect(f"portable spending=[Fuel={interval}]", invoke("portable", client))
        invoke("verify", client, draw, 2, 0, "--spends", f"Fuel={paid}")
        invoke("run", client, draw - 1, 2, 0, reject=True)

    for n in range(1, 41):
        terms = ["1"] + ["0"] * (n - 1)
        for expression in [" + ".join(terms), balanced(terms)]:
            check(expression, "1" if n <= 32 else "0..5", 1, 2 * n + 4)

    # Recovering a result without inspecting an operand must still pay for it.
    check("select(1, 2, identity(3))", "2", 2, 11)
    check("select(0, 2, identity(3))", "0..5", 3, 11)
    check("select(1, 2, 3)", "2", 2, 9)
    check("select(1, 2, 3 + 0 + 0)", "2", 2, 13)


def funded_paths(folder):
    """Only storage refusals disappear once the portable price fits."""
    path = folder / "paid.lor"
    client = """proc take(quota(Calls) q) ensures q.balance == q.balance - 1 {
      if split q 1 as fee { spend fee; } else {}
    }
    pool steps 16 cells 6 frames 1 publishes ([42]) spends (Calls = 1)
        with (quota(Calls) q = 1) {
      array out;
      reserve out 1 { fill out 42; call take(q); } else {}
      publish out;
    }"""
    path.write_text(client)
    expect("portable header proved published=[[42]] spends=[Calls=1]",
           invoke("portable", path, "--header"))
    invoke("portable", path, 16, 5, 1, "--published", "42", reject=True)
    invoke("portable", path, 16, 6, 1, "--published", "42", "--spends", "Calls=0", reject=True)
    expect("published=[[]] spends=[Calls=0]", invoke("explore", path, 0))
    invoke("verify", path, 14, 4, 1, "--published", "42", "--spends", "Calls=1")
    invoke("verify", path, 16, 2, 1, "--published", "42", reject=True)

    # Rebinding is opaque even when the linked provider always charges.
    path.write_text(client.replace(" ensures q.balance == q.balance - 1", ""))
    invoke("check", path)
    expect("cannot prove spends=", invoke("portable", path, "--header", reject=True))
    expect("portable spending=[Calls=0..1]", invoke("portable", path, "--published", "42"))
    # A comparison against a user limit is still observable at any size,
    # both for a directly matched reservation and a first-class issue.
    for width, limit, result in [(0, 0, "-"), (2, 2, "7,7"), (2, 1, "99")]:
        for statement in [f"reserve a n upto {limit} {{ fill a 7; }} else {{ push a 99; }}",
                          f"issue a n upto {limit}; match a {{ left {{ fill a 7; }} "
                          "right { push a 99; } }"]:
            path.write_text(f"pool {{ array a; word n = {width}; {statement} publish a; drop n; }}")
            invoke("portable", path, "--published", result)
            invoke("verify", path, 100, 100, 0, "--published", result)
            invoke("portable", path, "--published", "99" if result != "99" else "7,7", reject=True)


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        reject_ownership(Path(folder) / "bad.lor")
        contracts(Path(folder))
        balance_words(Path(folder))
        spending(Path(folder))
        examples(Path(folder))
        allowances(Path(folder))
        portable(Path(folder))
        portable_conservation(Path(folder))
        compare_reports(Path(folder))
        spending_ranges(Path(folder))
        funded_paths(Path(folder))
        word_budget(Path(folder))
        scoped_requests(Path(folder))
        workers(Path(folder))
        pairs(Path(folder))
        model_cases(Path(folder) / "model.lor")
