"""Check local direct and amortized prices against the G8 review case."""

from pathlib import Path
import re
from tempfile import TemporaryDirectory

from source import expect, invoke, quote, run


KERNEL = """
fn sq(mut array a) steps infer {
  for i in 0 .. len(a) { for j in 0 .. len(a) {} }
}
"""
SMALL = "array a; push a 1; push a 2; call sq(a); drop a;"
LARGE = "array big; repeat 1000 { push big 0; } drop big;"


def check(path, body, steps, cells, frames):
    path.write_text(KERNEL + "pool { " + body + " }")
    estimate = invoke("check", path, steps, cells, frames)
    static = tuple(map(int, re.findall(r"<=(\d+)", estimate)))
    concrete = invoke("funding", path, cells)
    draw, work, peak, depth = map(int, re.findall(r"=(\d+)", concrete))
    assert len(static) == 3 and all(a <= b for a, b in zip((draw, peak, depth), static)), (
        estimate, concrete
    )
    expect(f"grant={draw} work={work} cells={peak} frames={depth}",
           invoke("run", path, steps, cells, frames))
    return static


def g8(path):
    check(path, SMALL, 19, 4, 1)
    quote(path, 19, 4, 1)
    check(path, LARGE, 6002, 3001, 0)
    quote(path, 6002, 3001, 0)
    # A future resize cannot increase an earlier kernel's price. Reversing
    # these two closed phases must also forget the released buffer's length.
    for body in [SMALL + LARGE, LARGE + SMALL]:
        steps, cells, frames = check(path, body, 10000, 4096, 5)
        assert (steps, cells, frames) == (6021, 3001, 1)
        run(path, 4096, 4055, 4055, 1537, 1)
    # A loop hidden behind an untaken branch must still be funded.
    check(path, f"if 0 {{ {LARGE} }} else {{ {SMALL} }}", 6004, 3001, 1)
    quote(path, 6004, 3001, 1)
    run(path, 4096, 21, 21, 4, 1)


def ownership(path):
    # Dropping only one component leaves all sibling lengths and potential live.
    # Underestimating that length would make the quadratic call unaffordable.
    branch = """array a; repeat 12 { push a 0; }
      array gone; word flag = 1;
      if flag { drop gone; } else { drop gone; }
      drop flag;
      call sq(a); drop a;"""
    check(path, branch, 500, 128, 2)
    # Keep a pending owner's promised slots live across an unrelated release.
    check(path, """array a; array spare; reserve a 12 {
      drop spare; fill a 9; array spare;
    } else {} drop spare; call sq(a); drop a;""", 500, 128, 2)
    # No whole-program budget may mix an amortized loop with unaccounted
    # input potential. The first push in the loop finds a full backing block.
    check(path, """array a; repeat 64 { push a 1; }
      repeat 8 { push a 0; } drop a;""", 500, 256, 0)


def budgets(path, src):
    """Both static estimates must cover a run at the quoted cell allowance."""
    path.write_text(src)
    bounds = []
    for mode in ("check", "portable"):
        estimate = invoke(mode, path)
        bound = tuple(map(int, re.findall(r"<=(\d+)", estimate)[:3]))
        assert len(bound) == 3, estimate
        invoke(mode, path, *bound)
        invoke("run", path, *bound)
        bounds.append(bound)
    return bounds


def live_size(path):
    # A zero balance still owns one cell. It cannot keep an old array's
    # length or potential alive after that array has been dropped.
    body = """{array a; repeat 4096 { push a 1; } drop a;
               array small; call sq(small); drop small;}"""
    plain = budgets(path, KERNEL + "pool " + body)
    quota = budgets(path, KERNEL + "pool with (quota(Noop) q = 0) " + body)
    for (steps, cells, _), extra in zip(plain, quota):
        assert steps <= 24582 and extra == (steps + 2, cells + 1, 1), (plain, quota)

    # Each scheduled probe still runs. Only the temporary split owner
    # can be reused between visits.
    def visit(n):
        return budgets(path, """pool with (quota(Calls) q = 1) {
          array input; push input 1;
          for x in input upto %d { if split q 1 as part { spend part; } else {} }
          drop input;
        }""" % n)

    short = visit(1)
    long = visit(4096)
    assert long[0][1] <= 6 and long[1][1] == short[1][1] == 6, (short, long)
    expect("minimum draw=4107 work=4107 cells=4", invoke("funding", path, 4))


def argument_sizes(path):
    target = "array a; push a 1; push a 2;"
    other = "array big; repeat 64 { push big 0; }"

    def quote_at(call, kernel=KERNEL, readers=""):
        out = []
        for phase in (call + other + "drop big;", other + call + "drop big;", other + "drop big;" + call):
            tail = "drop r;" if readers else ""
            out.append(budgets(path, kernel + "pool {" + target + readers + phase + tail + "drop a;}"))
        return out

    for call in ("call sq(a);", "repeat 5 { call sq(a); }"):
        early, late, dropped = quote_at(call)
        assert early == late == dropped and early[1][0] < 500, (early, late, dropped)

    # Reusing the entry length for all five visits would underprice this loop.
    changing = "repeat 5 { push a 3; call sq(a); }"
    estimates = budgets(path, KERNEL + "pool {" + target + other + changing + "drop a; drop big;}")
    assert all(490 < steps < 1000 for steps, _, _ in estimates), estimates

    # Duplicate readers contribute their common length once. An actual
    # long reader still contributes, even when the target is tiny.
    readers = "array r; repeat 4 { push r 2; }"
    read = """fn scan(mut array a, array b, array c) steps infer {
      for i in 0 .. len(b) { for j in 0 .. len(c) {} }
    }"""
    early, late, dropped = quote_at("call scan(a,r,r);", read, readers)
    assert early == late == dropped and early[1][0] < 500, (early, late, dropped)
    # The primary array can occupy both reader positions only on a
    # read-only call. Unrelated siblings must not change its maximum.
    same = quote_at("call scan(a,a,a);", read.replace("(mut array a", "(array a"))
    assert same[0] == same[1] == same[2] and same[0][1][0] < 500, same
    large = budgets(path, read + "pool {" + target + readers + other +
                    "call scan(a,big,big); drop big; drop r; drop a;}")
    assert all(steps > 4500 for steps, _, _ in large), large

    # The stream runs twice on success. Neither pass reads the target
    # or the unrelated array. A refusal must still leave both owners live.
    stream = "stream copy(mut array a, array b) steps infer { for x in b { emit a x; } }"
    for count in (1, 5):
        call = "repeat %d { call copy(a,r) upto 4 {} else {} }" % count
        early, late, dropped = quote_at(call, stream, readers)
        assert early[1][0] == late[1][0] == dropped[1][0] < 900, (early, late, dropped)

    # Both exits of a fallible request reach the next loan. The larger
    # array occurs only when the replacement block can coexist with the old.
    choices = budgets(path, KERNEL + """pool { array a; push a 1;
        reserve a 4 { fill a 2; } else {} call sq(a); drop a;
    }""")
    assert all(steps >= 51 for steps, _, _ in choices), choices
    expect("cells=2..6 draw=13", invoke("explore", path, 2))
    expect("cells=7..inf draw=51", invoke("explore", path, 2))

    # The selected body knows which formal it uses. Either implementation
    # may be selected under the public price for both arrays together.
    def wrapper(which):
        return budgets(path, KERNEL + "proc wrap(array a, array big) { call sq(" + which +
                       "); } pool {" + target + other + "call wrap(a,big); drop a; drop big;}")

    small, big = wrapper("a"), wrapper("big")
    assert small[0][0] < 500 and big[0][0] > 4500, (small, big)
    assert small[1] == big[1] and big[1][0] >= big[0][0], (small, big)


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        file = Path(tmp) / "g8.lor"
        g8(file)
        ownership(file)
        live_size(file)
        argument_sizes(file)
    print("Local prices, released owners, visits and argument sizes passed.")
