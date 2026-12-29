"""Eight writing tasks that each combine several skills."""

from textwrap import dedent

from tasks import KITCHEN, OLD, POOL_NOTE, QUEUE, TASKS, src, stub

COMPOSITE = []


def add(name, files, ask, output, tests, reference):
    COMPOSITE.append(dict(id=f"composite-{name}", skill="composite", kind="write", files=files, ask=src(ask),
                          outputs=[output], tests=tests, reference={output: src(reference)}, hidden={}))


def kernel_ask(head, spec):
    return dedent(f"""
        Write `kernel.lorlib` containing this function, with exactly this first line. It may use
        helper functions declared before it.

        ```v
        {head} {{
        ```

        """) + dedent(spec)


SORT = "fn sort(mut array buf) steps at_most (60*n + 60)*n + 60"
add("sort", {}, kernel_ask(SORT, "Sort the words in place into ascending unsigned order."), "kernel.lorlib",
    [("kernel", SORT, "sort")], SORT + """ {
  for end in reverse 1 .. len(buf) {
    for i in 0 .. len(buf) {
      if index j = i + 1 in buf {
        let a = 0;
        let b = 0;
        load buf[i] into a;
        load buf[j] into b;
        if a > b { swap buf[i] buf[j]; }
      }
    }
  }
}
""")
DEDUPE = "fn dedupe(mut array buf) returns word steps at_most 60*n + 60"
add("dedupe", {}, kernel_ask(DEDUPE, """
    Keep the first word of every run of equal neighbours and move the kept words to the front
    in their original order. Set every later position to 0. Return the number of words kept.
    """), "kernel.lorlib", [("kernel", DEDUPE, "dedupe")], DEDUPE + """ {
  let kept = 0;
  let last = 0;
  for i in 0 .. len(buf) {
    let x = 0;
    load buf[i] into x;
    store buf[i] 0;
    if (kept == 0) | (x != last) {
      if index j = kept in buf { store buf[j] x; }
      set kept = kept + 1;
      set last = x;
    }
  }
  return kept;
}
""")

INSERT = """
export insert;

proc insert(array xs, word value) returns ((array | array) xs)
    budget steps s + 40*n + 40 cells 2*s + 8 frames 3 growth 2
    ensures xs.left when xs.spare >= 1
    ensures xs.left.length == xs.length + 1
    ensures xs.right.contents == xs.contents {
  issue xs 1;
  match xs {
    left {
      fill xs 4294967295;
      call place(xs, value);
      left xs array;
    }
    right { right xs array; }
  }
}
"""
PLACE = """
fn place(mut array xs, word carry) steps infer {
  let displaced = 0;
  for item in xs {
    if item > carry {
      set displaced = item;
      set item = carry;
      set carry = displaced;
    }
  }
}
"""
INSERTED = INSERT.replace("export insert;\n", "export insert;\n" + PLACE)
add("insert", {"library.lorlib": src(stub(INSERT))}, """
    Complete `library.lorlib`. The input array is sorted in ascending unsigned order. On the left
    exit `insert` returns it with `value` added in its sorted place. The right exit means
    that no storage was available. You may add private functions before the procedure. Leave
    all other text unchanged. Every promise and budget must be proved by the checker.
    """, "library.lorlib", [("against",), ("behaviour", """
    use "library.lorlib";
    pool {
      array a;
      push a 2; push a 5; push a 5; push a 9;
      call insert(a, 5); match a { left {} right {} }
      call insert(a, 1); match a { left {} right {} }
      call insert(a, 4294967295); match a { left {} right {} }
      drop a;
    }
    """, "[[1,2,5,5,5,9,4294967295]]")], INSERTED)

PAIR = """
use "stack.lorlib";

export Pair, open_pair, step, close_pair;

linear Pair = (Stack, Stack)
  measure a_left = first.left_over
  measure b_left = second.left_over
  resume step cancel close_pair;

proc open_pair(array a, array b) returns (Pair job)
    ensures job.a_left == a.length
    ensures job.b_left == b.length {
  call start(a);
  call start(b);
  pack a b as job;
  seal job as Pair;
}

proc step(Pair job) returns (((saved, (saved, Pair)) | (array, array)) job)
    budget steps s + 80 cells 2*s + 16 frames 2 growth 1
    ensures job.left when job.a_left >= 1 && job.b_left >= 1
    ensures job.right when job.a_left <= 0
    ensures job.right when job.b_left <= 0 {
  open job;
  unpack job as a b;
  call take(a) as (a);
  match a {
    left {
      unpack a as x a;
      call take(b) as (b);
      match b {
        left {
          unpack b as y b;
          pack a b as job;
          seal job as Pair;
          pack y job as rest;
          pack x rest as job;
          left job (array, array);
        }
        right {
          call stop(a) as (a);
          push a x;
          drop x;
          pack a b as job;
          right job (saved, (saved, Pair));
        }
      }
    }
    right {
      call stop(b) as (b);
      pack a b as job;
      right job (saved, (saved, Pair));
    }
  }
}

proc close_pair(Pair job) returns (array a, array b)
    ensures a.length == job.a_left
    ensures b.length == job.b_left {
  open job;
  unpack job as a b;
  call stop(a) as (a);
  call stop(b) as (b);
}
"""
add("pair", {"interface": ("stack.lorlib", src(QUEUE)), "pair.lorlib": src(stub(PAIR))}, """
    `Stack` in `stack.lorlib` yields the words of an array from its end. Complete `pair.lorlib`
    by writing every body marked `/* body */`. Each `step` takes one word from each stack and
    yields the word from `a`, then the word from `b`, then the next `Pair`. When either stack is empty
    it finishes and returns both arrays with every word that was not yielded still in place, in
    its original order. Leave all other text unchanged. Every promise and budget must be proved by
    the checker.
    """, "pair.lorlib", [("against",), ("behaviour", """
    use "stack.lorlib";
    use "pair.lorlib";
    pool {
      array a; push a 1; push a 2; push a 3;
      array b; push b 7;
      array seen;
      call open_pair(a, b) as (job);
      resume(job);
      match job {
        left {
          unpack job as x rest;
          unpack rest as y job;
          push seen x; push seen y; drop x; drop y;
          resume(job);
          match job {
            left { unpack job as x rest; unpack rest as y job; drop x; drop y; cancel(job) as (a, b); }
            right { unpack job as a b; }
          }
        }
        right { unpack job as a b; }
      }
      drop seen; drop a; drop b;
    }
    """, "[[3,7],[1,2],[]]")], PAIR)

ATOMIC = """
export Shop, open_shop, build, close_shop;

linear Shop = (quota(Wood), (quota(Nails), quota(Hours)))
  measure wood = first.balance
  measure nails = second.first.balance
  measure hours = second.second.balance;

proc open_shop(quota(Wood) w, quota(Nails) n, quota(Hours) h) returns (Shop shop)
    ensures shop.wood == w.balance
    ensures shop.nails == n.balance
    ensures shop.hours == h.balance {
  pack n h as rest;
  pack w rest as shop;
  seal shop as Shop;
}

proc build(Shop shop) returns ((Shop | Shop) shop)
    budget steps s + 20 cells 2*s + 3 frames 1 growth 0
    ensures shop.left when shop.wood >= 2 && shop.nails >= 9 && shop.hours >= 1
    ensures shop.right when shop.wood <= 1
    ensures shop.right when shop.nails <= 8
    ensures shop.right when shop.hours <= 0
    ensures shop.left.wood == shop.wood - 2
    ensures shop.left.nails == shop.nails - 9
    ensures shop.left.hours == shop.hours - 1
    ensures shop.right.wood == shop.wood
    ensures shop.right.nails == shop.nails
    ensures shop.right.hours == shop.hours {
  open shop;
  unpack shop as w rest;
  unpack rest as n h;
  if split w 2 as a {
    if split n 9 as b {
      if split h 1 as c {
        spend a;
        spend b;
        spend c;
        pack n h as rest;
        pack w rest as shop;
        seal shop as Shop;
        left shop Shop;
      } else {
        merge b into n;
        merge a into w;
        pack n h as rest;
        pack w rest as shop;
        seal shop as Shop;
        right shop Shop;
      }
    } else {
      merge a into w;
      pack n h as rest;
      pack w rest as shop;
      seal shop as Shop;
      right shop Shop;
    }
  } else {
    pack n h as rest;
    pack w rest as shop;
    seal shop as Shop;
    right shop Shop;
  }
}

proc close_shop(Shop shop) returns (quota(Wood) w, quota(Nails) n, quota(Hours) h)
    ensures w.balance == shop.wood
    ensures n.balance == shop.nails
    ensures h.balance == shop.hours {
  open shop;
  unpack shop as w rest;
  unpack rest as n h;
}
"""
add("atomic", {"library.lorlib": src(stub(ATOMIC))}, """
    Complete `library.lorlib` by writing every body marked `/* body */`. Leave all other text
    unchanged. Every promise and budget must be proved by the checker.
    """, "library.lorlib", [("against",)], ATOMIC)

TIGHT = """
use "kitchen.lorlib";

pool STEPS spends (Eggs = 3, Flour = 6)
  with (quota(Eggs) eggs = 7, quota(Flour) flour = 9) {
  array log;
  if split eggs 5 as e {
    if split flour 7 as f {
      call open_kitchen(e, f) as (kitchen);
      repeat 4 {
        call take(kitchen);
        match kitchen { left { push log 1; } right { push log 0; } }
      }
      call close_kitchen(kitchen) as (e, f);
      merge f into flour;
    } else {}
    merge e into eggs;
  } else {}
  push log eggs.balance * 100 + flour.balance;
  drop log;
}
"""
add("budget", {"interface": ("kitchen.lorlib", KITCHEN)}, """
    Import `kitchen.lorlib`. Write one pool that is granted 7 `Eggs` and 9 `Flour`.

    1. Create an array for a log. Delegate 5 eggs and then 7 flour to a new kitchen. If either
       share is refused, skip to step 3.
    2. Visit the kitchen four times in a loop. Each time call `take`, then push 1 on success or 0
       on refusal. Close the kitchen and merge both shares back.
    3. Push `eggs.balance * 100 + flour.balance` once. Drop the log.

    Give the pool a header with `steps`, `cells`, `frames` and `spends`. The three budget numbers
    must equal the portable estimate that the checker reports. The spending must be exact.
    Every conforming library must satisfy the header and give the same last released array.
    """, "client.lor", [("tight", "Eggs", "Flour"), ("portable", "--suffix", "1,1,1,0,403")],
    TIGHT.replace("STEPS", "steps 101 cells 18 frames 1"))

add("reserve", {"interface": ("log.lorlib", OLD)}, dedent(POOL_NOTE) + dedent("""
    Import `log.lorlib`. Create one array and use three calls of `note` to append 10, 20 and 30
    to it. Drop it. It is the last array released.

    The last released array must be `10,20,30` for **every** library that conforms to the
    interface and at every memory size that admits the program. You may do other work before the
    calls.
    """), "client.lor", [("portable", "--suffix", "10,20,30")], """
    use "log.lorlib";
    pool {
      array a;
      push a 0; trim a;
      call note(a, 10); match a { left {} right {} }
      push a 0; trim a;
      call note(a, 20); match a { left {} right {} }
      push a 0; trim a;
      call note(a, 30); match a { left {} right {} }
      drop a;
    }
    """)

add("bump", {}, dedent(POOL_NOTE) + dedent("""
    Design a program whose exact minimum draw is highest at a middle range of memory sizes. As
    memory grows from the smallest size that admits the program, `lorenz explore` must show the
    draw going up at some size and later down to less than that peak. Use no imports and at most
    40 lines.
    """), "client.lor", [("bump",)], """
    pool {
      array log;
      push log 11;
      push log 23;
      array scratch;
      push scratch 5;
      push scratch 6;
      word missed = 0;
      issue log 1;
      match log { left { fill log 7; } right { set missed = 1; } }
      drop scratch;
      if missed {
        issue log 1;
        match log { left { fill log 8; } right {} }
      } else {}
      drop log;
      drop missed;
    }
    """)
