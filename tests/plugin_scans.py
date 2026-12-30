"""Check scan prices, counter snapshots, and length facts on both sides of a branch."""
from pathlib import Path
from tempfile import TemporaryDirectory

from plugin_meter import MASK
from plugin_repeat import check
from plugins import expect, invoke


REVERSE = """stream recent(mut array dst, array history, word count) returns word steps infer {
  let i = len(history);
  repeat min(count, len(history)) {
    set i = i - 1;
    if index x = i in history { emit dst x; }
  }
  return 1;
}
plugin recent upto 4096 publish with quota(Calls);
"""

CHANGE = """stream snapshot(mut array dst, array history, word count) returns word steps infer {
  let k = min(count, len(history));
  repeat min(k,7) {
    set k = count;
    if count == 1 { break; }
    emit dst k;
  }
  return 1;
}
plugin snapshot upto 16 publish with quota(Calls);
"""


def descending(words, count):
    return words[::-1][:count]


def samples():
    for n in (0, 1, 6, 7, 8, 10):
        for requested in (0, 1, 3, MASK):
            yield list(range(n)), [requested]


def prices(tmp):
    src = tmp / "recent.lor"
    src.write_text(REVERSE)
    check(tmp, src, 4096, lambda n: (11*n + 15, 2*n), descending, samples())
    expect("steps<=45071 cells<=8192", invoke("price", src, 4096))
    # Multiply both capped terms by their rates before adding them.
    # This exact linear ceiling needs min(n,k) <= n even for a huge k.
    linear = REVERSE.replace("steps infer", "budget steps 11*n + 11 width n")
    src.write_text(linear)
    expect("steps<=11*n + 15", invoke("check", src))
    src.write_text(linear.replace("+ 11", "+ 10"))
    expect("pass step estimate", invoke("check", src, reject=True))

    # If the static limit wins, no final zero probe is executed.
    capped = REVERSE.replace("min(count, len(history))", "min(min(count,len(history)),7)")
    src = tmp / "capped.lor"
    src.write_text(capped)
    check(tmp, src, 4096, lambda n: (9*min(n, 7) + 2*min(n+1, 7) + 15, n+min(n, 7)),
          lambda xs, count: descending(xs, min(count, 7)), samples())
    pinned = capped.replace("steps infer", "budget steps 88 width 7")
    src.write_text(pinned)
    expect("steps<=92 cells<=7", invoke("price", src, 0))
    src.write_text(pinned.replace("steps 88", "steps 87"))
    expect("pass step estimate", invoke("check", src, reject=True))


def changes(tmp):
    src = tmp / "change.lor"
    src.write_text(CHANGE)
    check(tmp, src, 16, lambda n: (6*min(n, 7) + 2*min(n+1, 7) + 15, n+min(n, 7)),
          lambda xs, k: [] if k == 1 else [k]*min(k, len(xs), 7), samples())
    # A reassignment on one path before the snapshot invalidates both
    # the step and scratch bounds. The other path alone proves neither.
    reassigned = CHANGE.replace("  repeat", "  if count { set k = count; }\n  repeat")
    src = tmp / "reassigned.lor"
    src.write_text(reassigned)
    check(tmp, src, 16, lambda n: (75, n+7),
          lambda xs, k: [] if k == 1 else [k]*min(k, 7), [([], [MASK]), ([2], [3])])
    src.write_text(reassigned.replace("steps infer", "steps at_most 8*n + 20"))
    expect("pass step estimate", invoke("check", src, reject=True))
    src.write_text(reassigned.replace("if count { set k = count; }", "if count { set k = 0; }"))
    expect("steps<=21 cells<=0", invoke("price", src, 0))


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        prices(Path(folder))
        changes(Path(folder))
