"""Prices, iteration and preservation of independent observations in long loops."""

from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

from source import ROOT, expect, invoke

EX = ROOT / "examples/quotas"
MAX = (1 << 32) - 1


def frames(tmp):
    """Keeping an unrelated owner live should preserve a provable debit."""
    client = tmp / "surroundings.lor"
    for before, after, drops in [
        ("array a;", "drop a;", ["-"]),
        ("array a; push a 7;", "drop a;", ["7"]),
        ("array a; array b; pack a b as p;", "unpack p as a b; drop a; drop b;", ["-", "-"]),
    ]:
        client.write_text(f"""pool with (quota(Fuel) q = 5000) {{
          {before}
          repeat 4096 {{ if split q 1 as t {{ spend t; }} else {{}} }}
          {after}
        }}""")
        invoke("portable", client, "--spends", "Fuel=4096")
        invoke("verify", client, 30000, 8, 0, "--drops", *drops, "--spends", "Fuel=4096")

    # Failure to check a change to the sequence would extrapolate the first debit.
    client.write_text("""pool with (quota(Fuel) q = 5000) {
      array a; push a 91;
      repeat 3000 { if pop x = a { if split q 1 as t { spend t; } else {} } }
      drop a;
    }""")
    invoke("portable", client, "--spends", "Fuel=1")
    invoke("portable", client, "--spends", "Fuel=3000", reject=True)
    invoke("verify", client, 9014, 4, 0, "--drops", "-", "--spends", "Fuel=1")


def procedure_facts(tmp):
    """A reference to a caller's data survives the fresh variables used in the loop proof."""
    def split(q, amount, t, body, explicit):
        if explicit:
            return (f"split {q} {amount}; match {q} {{ left {{ unpack {q} as {q} {t}; "
                    + body + " } right {} }")
        return f"if split {q} {amount} as {t} {{ {body} }} else {{}}"

    client = tmp / "batch.lor"
    for outer, inner in product([False, True], repeat=2):
        # Include both sides of the point where the expanded loop first
        # exceeds the analysis allowance.
        for n in [1, 127, 256, 300, 490, 500, 512, 550, 750, 980, 985, 986, 1000,
                  1010, 1024, 1536, 2048, 3000, 3200 if inner else 4096]:
            pay = split("petty", 1, "t", "spend t;", inner)
            loop = f"repeat {n} {{ {pay} }} merge petty into q;"
            attempt = split("q", 5000, "petty", loop, outer)
            text = f"""proc charge(quota(Fuel) q, array audit)
                ensures audit.contents == audit.contents
                ensures q.balance >= q.balance - {n} {{
              {attempt}
            }}
            pool with (quota(Fuel) q = 5500) {{
              array audit; push audit 19;
              call charge(q, audit);
              drop audit;
            }}"""
            client.write_text(text)
            invoke("check", client)
            invoke("portable", client, "--spends", f"Fuel=0..{n}")
            invoke("verify", client, 30000, 5, 1, "--drops", "19", "--spends", f"Fuel={n}")
        client.write_text(text.replace("merge petty", "push audit 20; merge petty"))
        expect("cannot prove ensures audit.contents", invoke("check", client, reject=True))
        client.write_text(text.replace(f"- {n}", f"- {n-1}"))
        expect("cannot prove ensures q.balance", invoke("check", client, reject=True))


def authority(tmp):
    """Even a lost array fact cannot delegate an untouched resource."""
    client = tmp / "authority.lor"
    write = """pool with (quota(Calls) c = 450, quota(Slots) s = 5) {
      array log; push log 7;
      repeat 400 {
        reserve log 1 {
          fill log s.balance;
          if split c 1 as part { spend part; } else {}
        } else {}
      }
      drop log;
    }"""
    client.write_text(write)
    invoke("portable", client, "--spends", "Slots=0")
    invoke("portable", client, "--spends", "Calls=0", reject=True)
    invoke("verify", client, 4811, 6, 0, "--spends", "Slots=0,Calls=1..400")
    # With fewer cells, even the first append can refuse.
    invoke("verify", client, 4811, 4, 0, "--spends", "Calls=1..400", reject=True)
    (tmp / "process.lorlib").write_text((EX / "process.lorlib").read_text())
    client.write_text('use "process.lorlib";\n' +
                      write.replace("if split c 1 as part { spend part; } else {}", "call process(c);"))
    invoke("portable", client, "--spends", "Slots=0")
    invoke("portable", client, "--spends", "Calls=0", reject=True)

    # The same signature permits an idle body and a paying body.
    # The quota is behind a seal, a choice and a pair.
    audit = """linear Envelope = ((quota(Slots),saved) | (quota(Slots),saved));
    proc audit(Envelope e) budget steps s + 10 cells 2 * s + 1 frames 1 growth 0 {}
    pool with (quota(Slots) s = 5) {
      word x = 14; pack s x as e; right e (quota(Slots),saved); seal e as Envelope;
      call audit(e); open e;
      match e {
        left { unpack e as s x; drop x; }
        right { unpack e as s x; drop x; }
      }
    }"""
    debit = """{
      open e;
      match e {
        left { left e (quota(Slots),saved); }
        right {
          unpack e as s x;
          if split s 1 as t { spend t; } else {}
          pack s x as e; right e (quota(Slots),saved);
        }
      }
      seal e as Envelope;
    }"""
    for code, paid in [(audit, 0), (audit.replace("{}", debit), 1)]:
        client.write_text(code)
        invoke("portable", client, "--spends", "Slots=0", reject=True)
        invoke("verify", client, 15, 3, 1, "--spends", f"Slots={paid}")


def rates(tmp):
    """Each change must hold for an independent residual at every visit."""
    client = tmp / "rates.lor"

    def check(body, n, slots, calls, paid, draw, cells=3, frames=0):
        client.write_text(f"""pool with (quota(Slots) s = {slots}, quota(Calls) c = {calls}) {{
          repeat {n} {{ {body} }}
        }}""")
        expect("portable spending=[" + paid + "]", invoke("portable", client, "--spends", paid))
        invoke("verify", client, draw, cells, frames, "--spends", paid)
        invoke("verify", client, draw - 1, cells, frames, "--spends", paid, reject=True)

    one = "if split c 1 as t { spend t; } else {}"
    two = "if split s 2 as u { spend u; } else {}"
    check(one + two, 3000, 8201, MAX, "Slots=6000,Calls=3000", 27004)
    check(one + one, 3000, 8201, MAX, "Slots=0,Calls=6000", 27004)

    # The same charge can move a unit into another live owner until the final payment.
    for grant in [4095, 30000]:
        client.write_text(f"""pool with (quota(Calls) c = {grant}) {{
          if split c 0 as r {{
            repeat 4096 {{ if split c 1 as t {{ merge t into r; }} else {{}} }}
            spend r;
          }} else {{}}
        }}""")
        spent = f"Calls={min(4096, grant)}"
        invoke("portable", client, "--spends", spent)
        invoke("verify", client, 20486, 3, 0, "--spends", spent)

    # Rechecking with a symbolic balance must anticipate a later change of path.
    switch = f"if c.balance + 2 {{ {one} }} else {{ {two} }}"
    check(switch, 2400, 5, MAX, "Slots=4,Calls=1", 16810)
    client.write_text(client.read_text().replace("+ 2", "- 1000").replace(str(MAX), "3200"))
    invoke("portable", client, "--spends", "Slots=0,Calls=2400", reject=True)
    invoke("portable", client, "--spends", "Slots=4,Calls=2200")
    invoke("verify", client, 21208, 3, 0, "--spends", "Slots=4,Calls=2200")

    # At this size a failed symbolic guard must leave the ordinary
    # analysis enough visits to see the change of branch.
    for guard, calls, paid in [
        ("c.balance", 195, "Slots=5,Calls=195"),
        ("c.balance + 2", 205, "Slots=0,Calls=205"),
        ("c.balance - 4", 205, "Slots=5,Calls=201"),
    ]:
        client.write_text(f"""pool with (quota(Slots) s = 5, quota(Calls) c = {calls}) {{
          repeat 2048 {{
            if {guard} {{ {one} }} else {{ if split s 1 as u {{ spend u; }} else {{}} }}
          }}
        }}""")
        invoke("portable", client, "--spends", paid)
        invoke("verify", client, 25000, 3, 0, "--spends", paid)

    # The selected body is identical. Only the stronger public promise fixes the debit.
    lib = tmp / "rate.lorlib"
    client.write_text(f"""use "rate.lorlib";
    pool with (quota(Slots) s = 5, quota(Calls) c = {MAX}) {{
      repeat 4096 {{ call process(c); }}
    }}""")
    for name in ["exact.lorlib", "process.lorlib"]:
        lib.write_text((EX / name).read_text())
        invoke("portable", client, "--spends", "Slots=0,Calls=4096", reject=name == "process.lorlib")
        invoke("verify", client, 24580, 3, 1, "--spends", "Slots=0,Calls=4096")

    priority = EX / "priority.lor"
    amounts = "Passes=1200,Credits=3600"
    invoke("portable", priority, "--spends", amounts)
    invoke("check", priority)
    invoke("verify", priority, 18604, 3, 0, "--spends", amounts)
    expect("quota Credits peak=5000 net=3600 returned=1400", invoke("funding", priority, 3))


def cache(tmp):
    """One loop initializes the array. The next loop can drain it."""
    client = tmp / "cache.lor"
    example = EX / "cache.lor"
    text = example.read_text()
    body = "pool " + text[text.index("with ("):]
    invoke("check", example)
    for visits in (1, 16, 2048):
        client.write_text(body.replace("repeat 2048", f"repeat {visits}"))
        paid = f"Calls={visits-1},Reads=2"
        expect("cells<=7 ", invoke("portable", client, 11 + visits * 10, 7, 0, "--spends", paid))
        invoke("portable", client, 11 + visits * 10, 6, 0, reject=True)
        invoke("verify", client, 12 + visits * 7, 5, 0, "--drops", "-", "--spends", paid)
        invoke("verify", client, 12 + visits * 7, 4, 0, reject=True)

    for entries in [0, 1, 2, 3, 4, 7, 8, 9, 15, 16, 24, 32, 48, 128, 256, 512, 1024, 1536]:
        initializers = [f"repeat {entries} {{ push cache 7; }}"]
        if entries <= 128:
            initializers.append("push cache 7; " * entries)
        for init in initializers:
            client.write_text(body.replace("push cache 7;", init))
            calls = 2048 - entries
            reads = 2 * min(entries, 2)
            paid = f"Calls={calls},Reads={reads}"
            cells = 4 + 3 * entries
            steps = 20486 + 6 * entries
            invoke("portable", client, steps, cells, 0, "--spends", paid)
            invoke("verify", client, steps, cells, 0, "--drops", "-", "--spends", paid)

    # After 48 pushes and removals there are at least 48 spare slots.
    # Capacity doubled to 64. Treating the minimum as exact would skip the fee.
    client.write_text("""pool with (quota(Calls) c = 1) {
      array log; repeat 48 { push log 7; }
      repeat 2048 { if pop x = log {} }
      if log.spare - 48 { if split c 1 as t { spend t; } else {} } else {}
      drop log;
    }""")
    invoke("portable", client, "--spends", "Calls=0", reject=True)
    expect("drop length=0 capacity=64", invoke("trace", client, 16000, 150, 0))
    invoke("verify", client, 16000, 150, 0, "--spends", "Calls=1")

    # A zero growth contract suffices to reuse storage across an open call.
    take, idle = tmp / "take.lorlib", tmp / "skip.lorlib"
    signature = """export take;
    proc take(array log, quota(Reads) s)
      budget steps s + 15 cells 2 * s + 2 frames 1 growth 0"""
    take.write_text(signature + " { if pop x = log { if split s 1 as t { spend t; } else {} } }")
    idle.write_text(signature + " {}")
    client.write_text("""use "take.lorlib";
    pool steps 32777 cells 7 frames 1 with (quota(Reads) s = 4) {
      array log; push log 7;
      repeat 2048 { call take(log,s); }
      drop log;
    }""")
    invoke("portable", client, 32777, 7, 1, "--spends", "Reads=0..4")
    invoke("portable", client, 32777, 6, 1, reject=True)
    invoke("portable", client, "--spends", "Reads=1", reject=True)
    invoke("verify", client, 8206, 4, 1, "--spends", "Reads=1", "--drops", "-")
    invoke("relink", client, take, idle)
    take.write_text(signature + " { push log 1; }")
    expect("cannot prove budget", invoke("check", take, reject=True))


def optional_payments(tmp):
    """A visit can skip a four-unit fee. Neither possibility gives a fifth unit."""
    client = tmp / "optional.lor"

    def pay(amount, short=""):
        return f"if split c {amount} as t {{ spend t; }} else {{ {short} }}"

    def write(grant, success, failure="", provider=None):
        prefix = 'use "process.lorlib";' if provider else ""
        if provider:
            (tmp / "process.lorlib").write_text((EX / provider).read_text())
        client.write_text(prefix + f"""pool with (quota(Calls) c = {grant}) {{
          array log; push log 7;
          repeat 200 {{
            reserve log 1 {{ fill log c.balance; {success} }} else {{ {failure} }}
          }}
          drop log;
        }}""")

    for grant, maximum in [(3, 0), (11, 8), (801, 800), (MAX, 800)]:
        write(grant, pay(4))
        interval = f"Calls=0..{maximum}"
        invoke("portable", client, "--spends", interval)
        invoke("verify", client, 2409, 4, 0, "--spends", interval)
        invoke("verify", client, 2409, 386, 0, "--spends", f"Calls={maximum}")
        if maximum:
            invoke("portable", client, "--spends", f"Calls=0..{maximum - 1}", reject=True)
            invoke("portable", client, "--spends", f"Calls={maximum}")
            invoke("portable", client, "--spends", f"Calls={maximum + 1}..{maximum + 2}", reject=True)
            invoke("verify", client, 2409, 4, 0, "--spends", f"Calls=1..{maximum}", reject=True)

    # At four cells a refused reservation can be more expensive than a
    # success. Only the funded range rules out allocator refusal.
    write(1500, pay(4), pay(6))
    invoke("portable", client, "--spends", "Calls=800")
    invoke("portable", client, "--spends", "Calls=1200", reject=True)
    expect("net=1200 returned=300", invoke("funding", client, 4))

    # A residue can still be spent, or the last debit can change.
    for grant, success, refusal, false_limit, cells, paid in [
        (11, pay(4, pay(1)), "", 8, 386, 11),
        (801, pay("select(c.balance - 5, 4, 5)"), "", 800, 386, 801),
    ]:
        write(grant, success, refusal)
        invoke("portable", client, "--spends", f"Calls=0..{false_limit}", reject=True)
        expect(f"net={paid} returned={grant - paid}", invoke("funding", client, cells))

    # Joining two possible exits into one interval must not make it
    # possible to pay the last odd credit as part of a two-credit fee.
    client.write_text("""pool with (quota(Calls) c = 511, quota(Slots) s = 513) {
      array log; push log 7;
      repeat 256 {
        reserve log 1 { fill log c.balance; if split c 2 as f { spend f; } else {} } else {}
      }
      drop log;
    }""")
    invoke("portable", client, "--spends", "Calls=0..510,Slots=0")
    invoke("portable", client, "--spends", "Calls=0..509", reject=True)
    expect("net=510 returned=1", invoke("funding", client, 8192))

    # The same selected code can promise either a fixed fee or just a price.
    for provider in ["exact.lorlib", "process.lorlib"]:
        write(1000, "call process(c);", provider=provider)
        invoke("portable", client, "--spends", "Calls=0..200", reject=provider == "process.lorlib")
        invoke("verify", client, 2609, 386, 1, "--spends", "Calls=200")


def record_batch(tmp):
    """The spending promise survives an unknown starting balance and an opaque call."""
    direct, batch = EX / "log.lor", EX / "batch.lor"
    for file, depth in [(direct, 0), (batch, 1)]:
        expect(f"steps<={2404 + depth} cells<=603 frames<={depth}", invoke("check", file))
        expected = "800" if file == direct else "0..800"
        expect(f"portable spending=[Credits={expected}]", invoke("portable", file))
        invoke("portable", file, "--spends", "Credits=800", reject=file != direct)
        invoke("portable", file, "--spends", "Credits=0..799", reject=True)
        for cells, paid in [(3, 0), (4, 4), (386, 512), (387, 800)]:
            expect(f"peak=801 net={paid} returned={801 - paid}", invoke("funding", file, cells))
        for required, claim in [(3, "0..800"), (387, "800")]:
            expect(f"minimum cells={required} ", invoke("require", file, 2259 + depth, depth,
                                                       "--spends", "Credits=" + claim))
    expect("same drops and spending for cells>=3", invoke("compare", direct, batch, 3))

    lib = tmp / "record.lorlib"
    source = (EX / lib.name).read_text()
    lib.write_text(source)
    other = tmp / "candidate.lorlib"
    for old, new, field in [
        ("- 800", "- 799", "c.balance"),
        ("+ 200", "+ 199", "out.length"),
        ("- 200", "- 199", "out.spare"),
        ("split c 4", "split c select(c.balance - 5, 4, 5)", "c.balance"),
    ]:
        other.write_text(source.replace(old, new))
        expect(f"cannot prove ensures {field}", invoke("check", other, reject=True))
    other.write_text(source.replace("quota(Credits) c, array out", "array out, quota(Credits) c"))
    invoke("check", other)

    wrapper = tmp / "wrapper.lorlib"
    header = source[source.index("proc record"):source.index("{")]
    wrapper.write_text('use "record.lorlib"; export batch;\n' +
                       header.replace("proc record", "proc batch") + "{ call record(c, out); }")
    expect("ensures out.spare >= out.spare - 200", invoke("check", wrapper))
    chosen = tmp / "client.lor"
    chosen.write_text(batch.read_text().replace("Credits = 0..800", "Credits = 800"))
    invoke("check", chosen)
    result = invoke("portable", chosen)
    expect("portable spending=[Credits=0..800]", result)
    expect("header spending unproved (require with --spends Credits=800)", result)
    invoke("portable", chosen, "--spends", "Credits=800", reject=True)
    other.write_text(source.replace("- 800", "- 801"))
    invoke("check", other)
    expect("does not preserve ensures c.balance", invoke("relink", chosen, lib, other, reject=True))

    # Charging on refusal fits the cap. The linked programs differ on an empty log.
    other.write_text(source.replace("merge fee into c;", "spend fee;"))
    invoke("relink", chosen, lib, other)
    replacement = tmp / "replacement.lor"
    replacement.write_text(chosen.read_text().replace(lib.name, other.name))
    expect("at 3 cells, left drops=[[]] spends=[Credits=0] right drops=[[]] spends=[Credits=800]",
           invoke("compare", chosen, replacement, 3, reject=True))
    # Doing nothing also fits the cap, but violates the linked exact charge.
    other.write_text(source.replace("repeat 200", "repeat 0"))
    invoke("check", other, "--against", lib)
    expect("observed spends=[Credits=0]", invoke("relink", chosen, lib, other, reject=True))


def changing_fields(tmp):
    """Repeat the same saturating adjustment at a word or sequence length."""
    lib = tmp / "counts.lorlib"
    lib.write_text("""export add, remove, take;
      proc add(array out) ensures out.length == out.length + 4096 {
        repeat 4096 { push out 1; }
      }
      proc remove(array out) ensures out.length == out.length - 200
        ensures out.spare >= out.spare ensures out.spare <= out.spare + 200 {
        repeat 200 { if pop x = out {} }
      }
      proc take(quota(Calls) q, quota(Slots) s)
        ensures q.balance >= q.balance - 800
        ensures q.balance <= q.balance
        ensures s.balance >= s.balance - 200
        ensures s.balance <= s.balance {
        repeat 200 {
          if split q 4 as fee {
            if split s 1 as part { spend fee; spend part; } else { merge fee into q; }
          } else {}
        }
      }""")
    invoke("check", lib)
    lib.write_text(lib.read_text().replace("out.length - 200", "out.length - 201"))
    expect("cannot prove ensures out.length", invoke("check", lib, reject=True))


def choice_storage(tmp):
    """The largest reachable number of fixed cells matters once across all visits."""
    simple = """export Box, make, task, stop;
    linear Box = saved;
    proc make(saved x) returns (Box x) { seal x as Box; }
    proc task(Box x) budget steps s + 5 cells 2 * s + 1 frames 1 growth 0 {}
    proc stop(Box x) returns (saved x) budget steps s + 2 cells 2 * s + 0 frames 1 growth 0 {
      open x;
    }"""
    choice = (simple.replace("= saved;", "= (saved | (saved,saved));")
              .replace("{ seal x", "{ left x (saved,saved); seal x")
              .replace("open x;", "open x; match x { left {} right { unpack x as x y; drop y; } }"))
    two = choice.replace("growth 0 {}", """growth 0 {
      open x;
      match x {
        left { word y = 2; pack x y as x; right x saved; }
        right { word z = 3; drop z; right x saved; }
      }
      seal x as Box;
    }""")
    flip = two.replace("word z = 3; drop z; right x saved;",
                       "unpack x as x y; drop y; left x (saved,saved);")
    client = tmp / "boxes.lor"
    source = """use "choice.lorlib";
    pool {
      word x = 7; call make(x);
      repeat 1000 { call task(x); }
      call stop(x); drop x;
    }"""
    summaries = set()
    for name, code, work, peak in [
        ("simple", simple, 2005, 1), ("choice", choice, 2005, 1),
        ("two", two, 5005, 3), ("flip", flip, 3505, 2),
    ]:
        library = tmp / f"{name}.lorlib"
        library.write_text(code)
        summaries.add(invoke("interface", library))
        fixed = "1" if name == "simple" else "1..2"
        expect(f"resources fixed={fixed} arrays=no quotas=[]", invoke("interface", library, "--resources"))
        for n in (0, 1, 2, 1000):
            client.write_text(source.replace("choice.lorlib", library.name).replace("1000", str(n)))
            steps = 6 + n * 6
            cells = 1 + min(n, 1 if name == "simple" else 2)
            expect(f"steps<={steps} cells<={cells} frames<=1", invoke("portable", client, steps, cells, 1))
            invoke("portable", client, steps, cells - 1, 1, reject=True)
        expect(f"minimum draw={work} work={work} cells={peak} frames=1", invoke("funding", client, 3))
        invoke("verify", client, work, peak, 1)
        invoke("verify", client, work, peak - 1, 1, reject=True)
    assert len(summaries) == 1
    client.write_text(source.replace("pool {", "pool steps 6006 cells 3 frames 1 {"))
    for name in ["two", "flip", "simple"]:
        invoke("relink", client, tmp / "choice.lorlib", tmp / f"{name}.lorlib", reject=name == "simple")


def long_loops(tmp):
    client = tmp / "loop.lor"
    grants = "quota(Slots) q = 5, quota(Calls) c = 9"
    borrow = "if split q 1 as t { merge t into q; } else {}"
    pay = "if split c 1 as t { spend t; } else {}"
    for body, after, debit, steps, draw in [
        (borrow, "", 0, 20484, 20484),
        (pay, "", 9, 20484, 12310),
        (borrow, pay, 1, 20488, 20488),
    ]:
        client.write_text(f"pool with ({grants}) {{ repeat 4096 {{ {body} }} {after} }}")
        result = f"Slots=0,Calls={debit}"
        for mode in ["check", "portable"]:
            expect(f"steps<={steps} cells<=3 frames<=0", invoke(mode, client))
        expect(f"portable spending=[{result}]", invoke("portable", client, "--spends", result))
        invoke("portable", client, steps, 2, 0, reject=True)
        invoke("verify", client, draw, 3, 0, "--spends", result)
        invoke("verify", client, draw - 1, 3, 0, "--spends", result, reject=True)
        expect("minimum cells=3 ", invoke("require", client, draw, 0, "--spends", result))

    # A constant-rate segment can cover visits that never reach an invariant.
    large = grants.replace("c = 9", f"c = {MAX}")
    client.write_text(f"pool with ({large}) {{ repeat 4096 {{ {pay} }} }}")
    expect("portable spending=[Slots=0,Calls=4096]",
           invoke("portable", client, 20484, 3, 0, "--spends", "Slots=0,Calls=4096"))
    invoke("portable", client, "--spends", "Calls=4095", reject=True)
    invoke("verify", client, 20484, 3, 0, "--spends", "Slots=0,Calls=4096")

    # Agreement so far does not establish an invariant. The unseen
    # shortage changes the other quota on the very last visit.
    client.write_text("""proc fee(quota(Slots) q) ensures q.balance == q.balance - 1 {
      if split q 1 as t { spend t; } else {}
    }
    pool with (quota(Slots) q = 5, quota(Calls) c = 3999) {
      repeat 4000 {
        if split c 1 as t { spend t; } else { call fee(q); }
      }
    }""")
    invoke("portable", client, "--spends", "Slots=0", reject=True)
    invoke("portable", client, "--spends", "Slots=1,Calls=3999")
    invoke("verify", client, 20007, 3, 1, "--spends", "Slots=1,Calls=3999")

    # A procedure must cover every starting balance. The first visit
    # establishes two stable cases, empty and nonempty.
    provider = tmp / "cycle.lorlib"
    source = f"""export cycle;
    proc cycle(quota(Slots) q) budget steps s + 20481 cells 2 * s + 1 frames 1 growth 0
      ensures q.balance == q.balance {{
      repeat 4096 {{ {borrow} }}
    }}"""
    provider.write_text(source)
    client.write_text("""use "cycle.lorlib";
    pool steps 20483 cells 2 frames 1 spends (Slots = 0)
        with (quota(Slots) q = 1) { call cycle(q); }""")
    expect("cells<=2*s+1", invoke("check", provider))
    expect("linked steps<=20481 cells<=1 frames<=1", invoke("price", provider, "cycle", 0))
    expect("cells<=2 ", invoke("portable", client, "--spends", "Slots=0"))
    invoke("check", client)
    idle = tmp / "still.lorlib"
    idle.write_text(source.replace("repeat 4096", "repeat 0"))
    invoke("relink", client, provider, idle)
    provider.write_text(source.replace("2 * s + 1", "2 * s + 0"))
    expect("cannot prove budget", invoke("check", provider, reject=True))
    provider.write_text(source.replace("merge t into q;", "spend t;"))
    expect("cannot prove ensures", invoke("check", provider, reject=True))

    # A published call can hold temporary storage without carrying it
    # across visits. Its private refusal path still saves steps.
    lease = EX / "lease.lor"
    expect("steps<=24584 cells<=4 frames<=1",
           invoke("portable", lease, "--spends", "Calls=9,Slots=0"))
    expect("minimum draw=16410 work=16410 cells=4 frames=1", invoke("funding", lease, 4))
    invoke("check", lease, "--allow", "Slots=1,Calls=9")
    invoke("verify", lease, 16410, 4, 1, "--spends", "Calls=9,Slots=0")

    # A fixed number of names does not imply a fixed storage footprint.
    client.write_text("""pool { word x = 1; left x (saved,saved);
      repeat 3 {
        match x {
          left { word y = 2; pack x y as x; right x saved; }
          right { right x saved; }
        }
      }
      match x { left { drop x; } right { unpack x as x y; drop x; drop y; } }
    }""")
    expect("cells<=3 ", invoke("portable", client))
    invoke("portable", client, 13, 2, 0, reject=True)
    invoke("verify", client, 9, 2, 0)
    client.write_text("pool { array a; repeat 8 { push a 1; } drop a; }")
    expect("cells<=25 ", invoke("portable", client))
    expect("cells=13 ", invoke("funding", client, 13))
    invoke("verify", client, 50, 12, 0, reject=True)

    # The same loop may fill or refuse at different visits. Going from
    # two to three cells even uncovers a mandatory split that cannot fit.
    client.write_text("""pool with (quota(Calls) c = 4096) {
      array a;
      repeat 16 {
        reserve a 1 {
          fill a 1;
          if split c 1 as t { spend t; } else {}
        } else {}
      }
      drop a;
    }""")
    # At the proved portable price every allocation can succeed.
    expect("portable spending=[Calls=16]", invoke("portable", client))
    invoke("portable", client, 196, 51, 0, "--spends", "Calls=16")
    invoke("portable", client, 196, 51, 0, "--spends", "Calls=0..15", reject=True)
    schedule = invoke("explore", client, 0)
    expect("cells=2..2 draw=68 work=68 peak=2 frames=0 drops=[[]] spends=[Calls=0]", schedule)
    expect("cells=3..3 need 4 cells", schedule)
    invoke("verify", client, 196, 4, 0, "--spends", "Calls=1..16")
    expect("observed spends=[Calls=8]",
           invoke("verify", client, 196, 25, 0, "--spends", "Calls=16", reject=True))
    invoke("verify", client, 196, 26, 0, "--spends", "Calls=16")


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        frames(Path(folder))
        procedure_facts(Path(folder))
        authority(Path(folder))
        rates(Path(folder))
        cache(Path(folder))
        optional_payments(Path(folder))
        record_batch(Path(folder))
        changing_fields(Path(folder))
        choice_storage(Path(folder))
        long_loops(Path(folder))
    print("Loop prices, invariants, payment rates and preserved owner facts passed.")
