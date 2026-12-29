"""Forty-five basic tasks: fifteen skills with three variants each.

Prediction tasks ask for numbers that the checker computes. Writing tasks ask
for source that the checker accepts and hidden tests exercise. Every writing
task carries a reference solution so that the bench can show it is solvable.
"""

from textwrap import dedent


def src(text):
    return dedent(text).strip("\n") + "\n"


TASKS = []


def predict(skill, variant, files, ask, keys, truth):
    TASKS.append(dict(id=f"{skill}-{variant}", skill=skill, kind="predict", files=files,
                      ask=src(ask), keys=keys, truth=truth))


def write(skill, variant, files, ask, outputs, tests, reference, hidden=None):
    TASKS.append(dict(id=f"{skill}-{variant}", skill=skill, kind="write", files=files, ask=src(ask),
                      outputs=outputs, tests=tests, reference=reference, hidden=hidden or {}))


# Libraries shared by several tasks ---------------------------------------------------------

def store(kind, a, b, amount, extra=0):
    """A sealed pair of quotas. One visit takes one unit of a and `amount` of b."""
    A, B, K = a.capitalize(), b.capitalize(), kind.capitalize()
    back = f"pack {a} {b} as {kind}; seal {kind} as {K};"
    return src(f"""
    export {K}, open_{kind}, take, close_{kind};

    linear {K} = (quota({A}), quota({B}))
      measure {a} = first.balance
      measure {b} = second.balance;

    proc open_{kind}(quota({A}) {a}, quota({B}) {b}) returns ({K} {kind})
        ensures {kind}.{a} == {a}.balance
        ensures {kind}.{b} == {b}.balance {{
      pack {a} {b} as {kind};
      seal {kind} as {K};
    }}

    proc take({K} {kind}) returns (({K} | {K}) {kind})
        budget steps s + {9 + extra} cells 2*s + 2 frames 1 growth 0
        ensures {kind}.left when {kind}.{a} >= 1 && {kind}.{b} >= {amount}
        ensures {kind}.right when {kind}.{a} <= 0
        ensures {kind}.right when {kind}.{b} <= {amount - 1}
        ensures {kind}.left.{a} == {kind}.{a} - 1
        ensures {kind}.left.{b} == {kind}.{b} - {amount}
        ensures {kind}.right.{a} == {kind}.{a}
        ensures {kind}.right.{b} == {kind}.{b} {{
      open {kind};
      unpack {kind} as {a} {b};
      if split {a} 1 as one {{
        if split {b} {amount} as many {{
          spend one;
          spend many;
          {back}
          left {kind} {K};
        }} else {{
          merge one into {a};
          {back}
          right {kind} {K};
        }}
      }} else {{
        {back}
        right {kind} {K};
      }}
    }}

    proc close_{kind}({K} {kind}) returns (quota({A}) {a}, quota({B}) {b})
        ensures {a}.balance == {kind}.{a}
        ensures {b}.balance == {kind}.{b} {{
      open {kind};
      unpack {kind} as {a} {b};
    }}
    """)


DEPOT = store("depot", "crates", "fuel", 3)
KITCHEN = store("kitchen", "eggs", "flour", 2, 4)
FLEET = store("fleet", "vans", "miles", 5, 2)

ESTIMATE = """
Predict the exact portable estimate that the checker reports for `client.lor`
(the command `lorenz portable client.lor`), without rounding up.
"""
BUDGET_KEYS = ["steps", "cells", "frames"]

# 1. Straight-line price --------------------------------------------------------------------

predict("straight", 1, {"client.lor": src("""
    pool with (quota(Calls) q = 6) {
      array a;
      push a 5;
      push a 7;
      word total = len(a) * 3 + 1;
      trim a;
      push a total;
      drop a;
      drop total;
    }
    """)}, ESTIMATE, BUDGET_KEYS, ("portable",))
predict("straight", 2, {"client.lor": src("""
    pool with (quota(Calls) q = 6, quota(Bytes) b = 40) {
      array a;
      push a 5;
      if split q 2 as part {
        push a part.balance;
        merge part into q;
      } else {}
      array c;
      push c b.balance / 8 + 1;
      drop a;
      push c 3;
      drop c;
    }
    """)}, ESTIMATE, BUDGET_KEYS, ("portable",))
predict("straight", 3, {"client.lor": src("""
    pool {
      array a;
      push a 3;
      word w = 0;
      if len(a) > 1 {
        push a 8;
        push a 9;
      } else {
        set w = (len(a) + 4) * 2 - 1;
        set w = w * w + 3;
        set w = w / 5 + w % 7;
      }
      array b;
      push b w;
      drop a;
      push b 1;
      drop b;
      drop w;
    }
    """)}, ESTIMATE, BUDGET_KEYS, ("portable",))

# 2. A loop around a library call -----------------------------------------------------------


def loop(kind, a, b, x, y, times, body, tail=""):
    A, B = a.capitalize(), b.capitalize()
    return "\n".join([
        f'use "{kind}.lorlib";', "",
        f"pool with (quota({A}) {a} = {x}, quota({B}) {b} = {y}) {{",
        "  array log;", "  word done = 0;",
        f"  call open_{kind}({a}, {b}) as ({kind});",
        f"  repeat {times} {{", f"    call take({kind});", f"    match {kind} {{", *body, "    }", "  }",
        f"  call close_{kind}({kind}) as ({a}, {b});", *([tail] if tail else []),
        "  drop log;", "  drop done;", "}", ""])


predict("loop", 1, {"interface": ("depot.lorlib", DEPOT), "client.lor": loop(
    "depot", "crates", "fuel", 4, 10, 5,
    ["      left { set done = done + 1; push log done; }", "      right { push log 0; }"],
    "  push log fuel.balance;")}, ESTIMATE, BUDGET_KEYS, ("portable",))
predict("loop", 2, {"interface": ("kitchen.lorlib", KITCHEN), "client.lor": loop(
    "kitchen", "eggs", "flour", 6, 7, 8,
    ["      left { set done = done + 1; }", "      right {}"],
    "  push log done;")}, ESTIMATE, BUDGET_KEYS, ("portable",))
predict("loop", 3, {"interface": ("fleet.lorlib", FLEET), "client.lor": loop(
    "fleet", "vans", "miles", 3, 22, 4,
    ["      left { push log 1; push log 2; }",
     "      right { set done = done * 2 + 1; array spare; push spare done; drop spare; }"],
    "  push log vans.balance + miles.balance;")}, ESTIMATE, BUDGET_KEYS, ("portable",))

# 3. Prices that depend on an array's length --------------------------------------------------

SIZES = src("""
    export tag, blend;

    proc tag(array a, word x) returns (array a)
        budget steps s + 3*n + 6 cells 2*s + 3 frames 1 growth 1
        ensures a.length == a.length + 1 {
      push a x;
    }

    proc blend(array a) returns (array a)
        budget steps s + 5*n + 4 cells 2*s + 2 frames 1 growth 0
        ensures a.length == a.length {}
    """)
predict("sized", 1, {"interface": ("sizes.lorlib", SIZES), "client.lor": src("""
    use "sizes.lorlib";

    pool {
      array a;
      push a 9;
      push a 9;
      call tag(a, 7);
      call blend(a);
      drop a;
    }
    """)}, ESTIMATE, BUDGET_KEYS, ("portable",))
predict("sized", 2, {"interface": ("sizes.lorlib", SIZES), "client.lor": src("""
    use "sizes.lorlib";

    pool {
      array big;
      push big 1;
      push big 2;
      push big 3;
      push big 4;
      array a;
      push a 9;
      call tag(a, 7);
      call blend(a);
      drop big;
      call tag(a, len(a));
      call blend(a);
      drop a;
    }
    """)}, ESTIMATE, BUDGET_KEYS, ("portable",))
predict("sized", 3, {"interface": ("sizes.lorlib", SIZES), "client.lor": src("""
    use "sizes.lorlib";

    pool {
      array a;
      repeat 3 { call tag(a, 1); }
      call blend(a);
      trim a;
      array b;
      push b 2;
      call blend(b);
      drop b;
      drop a;
    }
    """)}, ESTIMATE, BUDGET_KEYS, ("portable",))

# 4. Pricing a kernel -----------------------------------------------------------------------


def kernel(variant, name, text, sizes):
    predict("kernel-price", variant, {"kernel.lorlib": src(text)}, f"""
        Predict the inferred body price of `{name}` (the number after `steps=` in
        `lorenz price kernel.lorlib {name} N`) for N = {", ".join(map(str, sizes))}.
        """, [f"n{n}" for n in sizes], ("price", name, sizes))


kernel(1, "smooth", """
    fn smooth(mut array buf, word floor) returns word steps infer {
      let last = floor;
      let hits = 0;
      for x in buf {
        if x < floor { set x = floor; set hits = hits + 1; }
        set last = max(last, x);
      }
      if hits == 0 { return last; }
      return last - hits;
    }
    """, (0, 1, 10))
kernel(2, "pairs", """
    fn pairs(mut array buf) steps infer {
      for i in 0 .. len(buf) / 2 {
        swap buf[2*i] buf[2*i+1];
      }
      for y in buf { set y = y + 1; }
    }
    """, (0, 1, 10))
kernel(3, "matches", """
    fn matches(array xs, word key) returns word steps infer {
      let count = 0;
      for x in xs {
        for y in xs {
          if x + y == key { set count = count + 1; }
        }
      }
      return count;
    }
    """, (0, 1, 10))

# 5. Exact cost of one run, with array growth ---------------------------------------------------


def exact_run(variant, text):
    predict("exact-run", variant, {"client.lor": src(text)}, """
        Predict what `lorenz funding client.lor 1000` reports: the exact minimum
        draw in steps and the exact peak in cells of the one run with 1000 cells.
        This is the actual run, not the portable estimate.
        """, ["draw", "cells"], ("funding", 1000))


exact_run(1, """
    pool {
      array a;
      push a 4;
      push a 6;
      push a 8;
      drop a;
    }
    """)
exact_run(2, """
    pool {
      array a;
      repeat 5 { push a 4; }
      issue a 2;
      match a {
        left { fill a 9; }
        right { push a 1; }
      }
      push a len(a);
      if pop x = a { push a x + 1; } else {}
      drop a;
    }
    """)
exact_run(3, """
    pool with (quota(Calls) q = 3) {
      array a;
      push a 1;
      word seen = 0;
      repeat 4 {
        if split q 1 as fee { spend fee; push a seen; } else { trim a; }
      }
      for x in a upto 4 { set seen = seen + x; }
      issue a 3;
      match a { left { cancel a; } right {} }
      push a seen;
      drop seen;
      drop a;
    }
    """)

# 6. Behaviour at every memory size -----------------------------------------------------------


SIZES_ASK = """
    Predict the exact minimum draw at every memory size, as reported by
    `lorenz explore client.lor 1`. Cover all sizes from 1 cell up. Use one line
    per range of sizes, in the form `LOW HIGH DRAW`, with `inf` as the last
    HIGH. Write `none` for DRAW where that many cells cannot admit the program
    at any number of steps. You may split a range, but every size must be right.
    """


def every_size(variant, text):
    predict("every-size", variant, {"client.lor": src(text)}, SIZES_ASK, ["ranges"], ("explore",))


every_size(1, """
    pool {
      array log;
      push log 11;
      push log 23;
      issue log 1;
      match log {
        left { fill log 7; }
        right { trim log; }
      }
      drop log;
    }
    """)
every_size(2, """
    pool {
      array log;
      push log 11;
      push log 23;
      array scratch;
      push scratch 5;
      push scratch 6;
      word missed = 0;
      issue log 1;
      match log {
        left { fill log 7; }
        right { set missed = 1; }
      }
      drop scratch;
      if missed {
        issue log 1;
        match log {
          left { fill log 8; }
          right {}
        }
      } else {}
      drop log;
      drop missed;
    }
    """)
every_size(3, """
    proc add(array log, array todo, word x) {
      issue log 1;
      match log {
        left { fill log x; trim todo; }
        right {}
      }
    }

    pool {
      array log;
      push log 4;
      push log 5;
      array todo;
      push todo 1;
      array scratch;
      push scratch 8;
      push scratch 8;
      push scratch 8;
      call add(log, todo, 6);
      drop scratch;
      if len(todo) { call add(log, todo, 6); } else {}
      for x in log upto 3 { array t; push t x; drop t; }
      drop todo;
      drop log;
    }
    """)

# 7. What can a provider spend? -------------------------------------------------------------


def poll(clauses):
    return src("""
    export poll;

    proc poll(quota(Calls) q, array out) returns (quota(Calls) q, array out)
        budget steps s + 12 cells 2*s + 4 frames 1 growth 1
        CLAUSES {
      if split q 1 as fee { spend fee; push out 1; } else {}
    }
    """).replace("CLAUSES", "\n    ".join(clauses))


def spending(variant, clauses, client):
    predict("spending", variant, {"interface": ("meter.lorlib", poll(clauses)), "client.lor": src(client)}, """
        Predict the range of `Calls` that `lorenz portable client.lor` reports after
        `portable spending=`. It covers every library that conforms to the interface.
        Write a single amount as a range with equal ends.
        """, ["low", "high"], ("spending",))


spending(1, ["ensures q.balance == q.balance - 1"], """
    use "meter.lorlib";

    pool with (quota(Calls) q = 5) {
      array out;
      call poll(q, out);
      call poll(q, out);
      if split q 2 as tip { spend tip; } else {}
      drop out;
    }
    """)
spending(2, ["ensures q.balance >= q.balance - 2"], """
    use "meter.lorlib";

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
    }
    """)
spending(3, ["ensures q.balance >= q.balance - 3", "ensures q.balance <= q.balance - 1"], """
    use "meter.lorlib";

    pool with (quota(Calls) q = 7) {
      array out;
      if split q 4 as part {
        call poll(part, out) as (part, out);
        call poll(part, out) as (part, out);
        merge part into q;
      } else {}
      if split q 3 as rest { spend rest; } else {}
      drop out;
    }
    """)

# 8. Will this replacement be accepted? -------------------------------------------------------

OLD = src("""
    export note;

    proc note(array log, word x) returns ((array | array) log)
        budget steps s + 14 cells 2*s + 4 frames 1 growth 1
        ensures log.left when log.spare >= 1
        ensures log.left.contents == log.contents ++ [x]
        ensures log.right.contents == log.contents {
      issue log 1;
      match log {
        left { fill log x; left log array; }
        right { right log array; }
      }
    }
    """)
NOTE_ASK = """
    `old.lorlib` is in use. Predict whether `lorenz check new.lorlib --against old.lorlib`
    accepts `new.lorlib`. Answer `yes` or `no`. If the answer is `no`, give the reason
    as `price` (a published limit is broken), `promise` (an `ensures` clause cannot be
    kept) or `signature`. If the answer is `yes`, give the reason as `none`.
    """


def swap(variant, new):
    predict("replacement", variant, {"old.lorlib": OLD, "new.lorlib": new}, NOTE_ASK,
            ["accepted", "reason"], ("against",))


swap(1, OLD.replace("right { right log array; }", "right { trim log; push log x; right log array; }"))
swap(2, OLD.replace("issue log 1;", "word twice = x * 2; set twice = twice / 2; drop twice;\n  issue log 1;"))
swap(3, OLD.replace("issue log 1;", "word mark = x;\n  drop mark;\n  issue log 1;"))

# 9. Which promises follow? -------------------------------------------------------------------


def outcome(variant, interface, client, keys, truth, ask):
    predict("outcomes", variant, {"interface": interface, "client.lor": src(client)}, ask, keys, truth)


ARRAY_ASK = """
    Every conforming library must give the same last released array. Predict that array,
    as numbers separated by commas.
    """
outcome(1, ("depot.lorlib", DEPOT), loop("depot", "crates", "fuel", 3, 8, 4,
        ["      left { set done = done + 10; push log done; }", "      right { push log done + 1; }"],
        "  push log crates.balance;\n  push log fuel.balance;")
        .replace("  drop log;\n  drop done;", "  drop done;\n  drop log;"),
        ["last"], ("last",), ARRAY_ASK)
outcome(2, ("kitchen.lorlib", KITCHEN), loop("kitchen", "eggs", "flour", 2, 9, 3,
        ["      left { set done = done * 2 + 1; }", "      right { set done = done + 100; }"],
        "  push log done;\n  push log flour.balance;"), ["last"], ("last",), ARRAY_ASK)
outcome(3, ("fleet.lorlib", FLEET), src("""
    use "fleet.lorlib";

    pool with (quota(Vans) vans = 5, quota(Miles) miles = 30) {
      array log;
      if split vans 2 as crew {
        if split miles 14 as range {
          call open_fleet(crew, range) as (fleet);
          repeat 3 {
            call take(fleet);
            match fleet { left { push log 1; } right { push log 0; } }
          }
          call close_fleet(fleet) as (crew, range);
          push log crew.balance;
          push log range.balance;
          merge range into miles;
        } else {}
        merge crew into vans;
      } else {}
      push log vans.balance;
      push log miles.balance;
      drop log;
    }
    """), ["last"], ("last",), ARRAY_ASK)

# Writing tasks ===============================================================================

# 10. A client from a written specification ---------------------------------------------------

POOL_NOTE = """
    Write one unnamed `pool` with no budget and no other header claims. Every owner must be
    closed. Do only what is described.
    """


def client(variant, files, spec, tests, reference):
    write("client", variant, files, dedent(POOL_NOTE) + "\n" + dedent(spec), ["client.lor"], tests,
          {"client.lor": src(reference)})


client(1, {}, """
    1. Create an array and push 3, 1, 4, 1, 5 in that order.
    2. Create a second array. Visit the first array in order and push twice the value of
       each word greater than 2 onto the second.
    3. Drop the first array. Push the second array's length onto itself. Drop it.
    """, [("drops", "3,1,4,1,5", "6,8,10,3")], """
    pool {
      array a;
      push a 3; push a 1; push a 4; push a 1; push a 5;
      array b;
      for x in a upto 5 { if x > 2 { push b x * 2; } else {} }
      drop a;
      push b len(b);
      drop b;
    }
    """)
client(2, {"interface": ("depot.lorlib", DEPOT)}, """
    Import `depot.lorlib`. The pool is granted 3 `Crates` and 11 `Fuel`.

    1. Create an array for a log. Delegate 2 crates and then 8 fuel to a new depot, keeping
       the rest in the pool. If either share is refused, skip to step 4.
    2. Call `take` three times. After each call push 1 on success and 0 on refusal.
    3. Close the depot. Push the fuel balance it returned, then merge both shares back.
    4. Push the pool's own crate balance and then its fuel balance. Drop the log.

    The last released array must be the same for every library that conforms.
    """, [("portable", "--suffix", "1,1,0,2,1,5"), ("portable", "--spends", "Crates=2,Fuel=6")], """
    use "depot.lorlib";

    pool with (quota(Crates) crates = 3, quota(Fuel) fuel = 11) {
      array log;
      if split crates 2 as c {
        if split fuel 8 as f {
          call open_depot(c, f) as (depot);
          repeat 3 {
            call take(depot);
            match depot { left { push log 1; } right { push log 0; } }
          }
          call close_depot(depot) as (c, f);
          push log f.balance;
          merge f into fuel;
        } else {}
        merge c into crates;
      } else {}
      push log crates.balance;
      push log fuel.balance;
      drop log;
    }
    """)
client(3, {}, """
    1. Create an array and push 1, 2 and 3.
    2. Try to reserve two more places in it, without requiring that memory is available.
       On success write 9 into both places. On refusal remove the last word instead.
    3. Push the array's length and drop it.

    Some memory sizes must take the first path and others the second.
    """, [("outcomes", "1,2,3,9,9,5", "1,2,2")], """
    pool {
      array a;
      push a 1; push a 2; push a 3;
      issue a 2;
      match a { left { fill a 9; } right { trim a; } }
      push a len(a);
      drop a;
    }
    """)

# 11. A kernel with a price ceiling -----------------------------------------------------------


def fn(variant, head, spec, tests, reference, model):
    write("kernel", variant, {}, dedent(f"""
        Write `kernel.lorlib` containing this function, with exactly this first line:

        ```v
        {head} {{
        ```

        """) + dedent(spec), ["kernel.lorlib"], [("kernel", head, model)] + tests,
        {"kernel.lorlib": src(reference)})


fn(1, "fn runmax(mut array buf) steps at_most 10*n + 6",
   "Replace each word by the largest word seen so far, counting itself.", [], """
   fn runmax(mut array buf) steps at_most 10*n + 6 {
     let top = 0;
     for x in buf {
       set top = max(top, x);
       set x = top;
     }
   }
   """, "runmax")
fn(2, "fn clamp(mut array buf, word cap) returns word steps at_most 13*n + 8",
   "Replace each word greater than `cap` by `cap`. Return how many words were replaced.", [], """
   fn clamp(mut array buf, word cap) returns word steps at_most 13*n + 8 {
     let hits = 0;
     for x in buf {
       if x > cap { set x = cap; set hits = hits + 1; }
     }
     return hits;
   }
   """, "clamp")
fn(3, "fn flip(mut array buf) steps at_most 10*n + 6",
   "Reverse the order of the words in place.", [], """
   fn flip(mut array buf) steps at_most 10*n + 6 {
     for i in 0 .. len(buf) / 2 {
       swap buf[i] buf[len(buf) - 1 - i];
     }
   }
   """, "flip")

# 12. A library that keeps published promises -----------------------------------------------------


def provider(skill, variant, reference, stub, note=""):
    write(skill, variant, {"library.lorlib": src(stub)}, dedent("""
        Complete `library.lorlib` by writing every body marked `/* body */`. Leave all other
        text unchanged. Every promise and budget must be proved by the checker.
        """) + dedent(note), ["library.lorlib"], [("against",)], {"library.lorlib": src(reference)})


def stub(text):
    """Replace each top-level procedure body by a marker."""
    out, depth = [], 0
    for line in src(text).splitlines():
        if depth == 0 and line.startswith((" ", "proc")) and line.endswith("{"):
            out.append(line + " /* body */ }")
            depth = 1
        elif depth and line == "}":
            depth = 0
        elif not depth:
            out.append(line)
    return "\n".join(out)


BOTH = """
export add_two;

proc add_two(array log, word x, word y) returns ((array | array) log)
    budget steps s + 24 cells 2*s + 12 frames 1 growth 4
    ensures log.left when log.spare >= 2
    ensures log.left.contents == log.contents ++ [x,y]
    ensures log.right.contents == log.contents {
  issue log 2;
  match log {
    left {
      cancel log;
      push log x;
      push log y;
      left log array;
    }
    right { right log array; }
  }
}
"""
ROOM = """
export prepare;

proc prepare(array a) returns ((array | array) a)
    budget steps s + 18 cells 2*s + 12 frames 1 growth 4
    ensures a.left when a.spare >= 4
    ensures a.left.spare >= 4
    ensures a.left.contents == a.contents
    ensures a.right.contents == a.contents {
  issue a 4;
  match a {
    left { cancel a; left a array; }
    right { right a array; }
  }
}
"""
PAY = """
export pay;

proc pay(quota(Calls) q, quota(Bytes) b)
    returns (((quota(Calls), quota(Bytes)) | (quota(Calls), quota(Bytes))) r)
    budget steps s + 12 cells 2*s + 2 frames 1 growth 0
    ensures r.left when q.balance >= 1 && b.balance >= 8
    ensures r.right when q.balance <= 0
    ensures r.right when b.balance <= 7
    ensures r.left.first.balance == q.balance - 1
    ensures r.left.second.balance == b.balance - 8
    ensures r.right.first.balance == q.balance
    ensures r.right.second.balance == b.balance {
  if split q 1 as fee {
    if split b 8 as size {
      spend fee;
      spend size;
      pack q b as r;
      left r (quota(Calls), quota(Bytes));
    } else {
      merge fee into q;
      pack q b as r;
      right r (quota(Calls), quota(Bytes));
    }
  } else {
    pack q b as r;
    right r (quota(Calls), quota(Bytes));
  }
}
"""
for i, text in enumerate((ROOM, PAY, BOTH), 1):
    provider("provider", i, text, stub(text))

# 13. A resumable owner -------------------------------------------------------------------------

TICKET = """
export Slot, begin, commit, abandon;

linear Slot = pending measure room = width sequence before = contents resume commit cancel abandon;

proc begin(array log) returns ((Slot | array) log)
    budget steps s + 8 cells 2*s + 3 frames 1 growth 1
    ensures log.left when log.spare >= 1
    ensures log.left.before == log.contents
    ensures log.right.contents == log.contents {
  issue log 1;
  match log {
    left { seal log as Slot; left log array; }
    right { right log Slot; }
  }
}

proc commit(Slot t, word x) returns (array t)
    budget steps s + 6 cells 2*s + 2 frames 1 growth 0 {
  open t;
  fill t x;
}

proc abandon(Slot t) returns (array t)
    budget steps s + 4 cells 2*s + 2 frames 1 growth 0
    ensures t.contents == t.before {
  open t;
  cancel t;
}
"""
METER = """
export Meter, start, record, finish;

linear Meter = (quota(Calls), array)
  measure calls = first.balance
  sequence data = second.contents
  resume record cancel finish;

proc start(quota(Calls) q, array out) returns (Meter m)
    ensures m.calls == q.balance
    ensures m.data == out.contents {
  pack q out as m;
  seal m as Meter;
}

proc record(Meter m, word x) returns ((Meter | Meter) m)
    budget steps s + 16 cells 2*s + 6 frames 1 growth 1
    ensures m.left when m.calls >= 1
    ensures m.right when m.calls <= 0
    ensures m.left.calls == m.calls - 1
    ensures m.left.data == m.data ++ [x]
    ensures m.right.calls == m.calls
    ensures m.right.data == m.data {
  open m;
  unpack m as q out;
  if split q 1 as fee {
    spend fee;
    push out x;
    pack q out as m;
    seal m as Meter;
    left m Meter;
  } else {
    pack q out as m;
    seal m as Meter;
    right m Meter;
  }
}

proc finish(Meter m) returns (quota(Calls) q, array out)
    ensures q.balance == m.calls
    ensures out.contents == m.data {
  open m;
  unpack m as q out;
}
"""
QUEUE = """
export Stack, start, take, stop;

linear Stack = array measure left_over = length resume take cancel stop;

proc start(array data) returns (Stack data)
    ensures data.left_over == data.length {
  seal data as Stack;
}

proc take(Stack job) returns (((saved, Stack) | array) job)
    budget steps s + 14 cells 2*s + 4 frames 1 growth 0
    ensures job.left when job.left_over >= 1
    ensures job.right when job.left_over <= 0
    ensures job.left.second.left_over == job.left_over - 1
    ensures job.right.length <= 0 {
  open job;
  if pop item = job {
    word value = item;
    seal job as Stack;
    pack value job as job;
    left job array;
  } else {
    right job (saved, Stack);
  }
}

proc stop(Stack job) returns (array job)
    ensures job.length == job.left_over {
  open job;
}
"""
for i, text in enumerate((TICKET, METER, QUEUE), 1):
    provider("resumable", i, text, stub(text))

# 14. Repair from a checker message ---------------------------------------------------------------


def repair(variant, name, broken, command, tests, reference, extra=None):
    write("repair", variant, {name: src(broken), **(extra or {})}, f"""
        `lorenz {command}` rejects `{name}` with this message.

        ```text
        MESSAGE
        ```

        Correct `{name}` with the smallest change that keeps its intended behaviour and every
        `ensures` or `delivers` promise. Reply with the whole corrected file.
        """, [name], tests, {name: src(reference)}, {"command": command})


LEAK = """
    pool with (quota(Calls) q = 4) {
      array out;
      if split q 2 as part {
        push out part.balance;
        merge part into q;
      } else {
        drop out;
      }
      push out q.balance;
      drop out;
    }
    """
repair(1, "client.lor", LEAK, "check client.lor", [("portable", "--suffix", "2,4"), ("portable", "--spends", "Calls=0")],
       LEAK.replace("else {\n        drop out;\n      }", "else {}"))
LATE = BOTH.replace("right { right log array; }", "right { trim log; right log array; }")
repair(2, "library.lorlib", LATE, "check library.lorlib", [("against",)], BOTH)
TIGHT = """
    pool steps 17 cells 8 frames 0 delivers ([4,4,2]) {
      array a;
      repeat 2 { push a 4; }
      word n = len(a);
      push a n;
      drop n;
      drop a;
    }
    """
repair(3, "client.lor", TIGHT, "check client.lor", [("header", "4,4,2")], TIGHT.replace("steps 17 cells 8", "steps 19 cells 8"))

# 15. Is the published contract strong enough? ------------------------------------------------------


def contract(variant, library, body, clause, text, goal, words):
    TASKS.append(dict(id=f"contract-{variant}", skill="contract", kind="contract", keys=["guaranteed", "clause"],
                      files={"interface": ("library.lorlib", src(library)), "client.lor": src(text)},
                      goal=goal, clause=clause, body=body, ask=src(f"""
        Is this guaranteed for every library that conforms to the interface: {words}?
        Answer `yes` or `no` as `guaranteed`. If it is `no`, give as `clause` one `ensures`
        clause that would make it guaranteed if the library published it. Use source syntax,
        starting with the word `ensures`. If it is `yes`, write `none`.
        """)))


contract(1, """
    export poll;

    proc poll(quota(Calls) q)
        budget steps s + 6 cells 2*s + 2 frames 1 growth 0 {
      if split q 1 as fee { spend fee; } else {}
    }
    """, "proc poll", "ensures q.balance == q.balance - 1", """
    use "library.lorlib";

    pool with (quota(Calls) q = 5) {
      if split q 3 as part {
        call poll(part);
        merge part into q;
      } else {}
    }
    """, ("--spends", "Calls=1"), "the client spends exactly one unit of `Calls`")
contract(2, """
    export record;

    proc record(array a, word x)
        budget steps s + 6 cells 2*s + 3 frames 1 growth 1
        ensures a.length == a.length + 1 {
      push a x;
    }
    """, "proc record", "ensures a.contents == a.contents ++ [x]", """
    use "library.lorlib";

    pool {
      array a;
      push a 5;
      call record(a, 9);
      drop a;
    }
    """, ("--suffix", "5,9"), "the last array released is `5,9`")
contract(3, """
    export poll;

    proc poll(quota(Calls) q)
        budget steps s + 6 cells 2*s + 2 frames 1 growth 0
        ensures q.balance >= q.balance - 1 {
      if split q 1 as fee { spend fee; } else {}
    }
    """, "proc poll", None, """
    use "library.lorlib";

    pool with (quota(Calls) q = 5) {
      if split q 1 as part {
        call poll(part);
        spend part;
      } else {}
    }
    """, ("--spends", "Calls=1"), "the client spends exactly one unit of `Calls`")
