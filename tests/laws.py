"""Laws of the Lorenz language, checked through the command line.

Each test states one law: a relation that must hold between answers of the
tool, or between an answer and arithmetic done here. No test pins a price.
A change to the cost table leaves every law standing; a change that breaks
an accounting, ownership or delivery guarantee does not.

The suite complements the tests beside it and repeats none of them. Those
pin exact numbers on the shipped examples and replay specific defects
(review.py and the *_review.py files); tests/Modules.lean and
tests/Replace.lean cover the loader and the individual replacement checks.

    python3 -B tests/laws.py [CLI] [--list] [-k TEXT] [-v]

--list prints the catalogue. -k runs the laws whose name or aspect contains
TEXT. -v shows the message behind every rejection a law relies on, which is
how to confirm that a program is refused for the intended reason.
"""

import argparse
import json
import re
import subprocess
import sys
import tempfile
from collections import namedtuple
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
MASK = 2**32 - 1
TIMEOUT = 20
AMPLE = (10**6, 4096, 16)  # steps, cells, frames far above any need here

LAWS = []
VERBOSE = False
Law = namedtuple("Law", "name aspect run")
Row = namedtuple("Row", "lo hi funded draw work peak frames drops")
Use = namedtuple("Use", "draw work peak frames")
Drop = namedtuple("Drop", "length capacity words")


class Failure(Exception):
    pass


def law(aspect):
    def register(function):
        LAWS.append(Law(function.__name__, aspect, function))
        return function
    return register


def require(condition, message):
    if not condition:
        raise Failure(message)


def with_header(source, steps, cells, frames, delivers=None):
    header = f"pool steps {steps} cells {cells} frames {frames}"
    if delivers is not None:
        header += " delivers (" + ", ".join(
            "[" + ",".join(map(str, words)) + "]" for words in delivers) + ")"
    require(source.count("pool {") == 1, "test program must have one bare pool")
    return source.replace("pool {", header + " {")


class Bench:
    """One law's scratch directory and its view of the command line."""

    def __init__(self, cli, directory):
        self.cli = cli
        self.directory = directory

    def file(self, name, text):
        path = self.directory / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(text if isinstance(text, bytes) else text.encode())
        return path

    def show(self, args):
        words = [a.name if isinstance(a, Path) else str(a) for a in args]
        return "lorenz " + " ".join(words)

    def call(self, *args, timeout=TIMEOUT):
        try:
            result = subprocess.run([self.cli, *map(str, args)],
                                    capture_output=True, timeout=timeout)
        except subprocess.TimeoutExpired:
            raise Failure(f"no answer within {timeout}s: {self.show(args)}")
        text = (result.stdout + result.stderr).decode("utf-8", "replace").strip()
        if result.returncode not in (0, 1):
            raise Failure(f"exit {result.returncode}: {self.show(args)}: {text[:160]}")
        return result.returncode == 0, text

    def ok(self, *args, timeout=TIMEOUT):
        accepted, text = self.call(*args, timeout=timeout)
        require(accepted, f"rejected: {self.show(args)}: {text[:200]}")
        return text

    def no(self, *args, timeout=TIMEOUT):
        accepted, text = self.call(*args, timeout=timeout)
        require(not accepted, f"accepted: {self.show(args)}: {text[:200]}")
        if VERBOSE:
            print(f"      {self.show(args)}: {text.splitlines()[0][:150] if text else ''}")
        return text

    def estimate(self, path):
        found = re.search(r"steps<=(\d+) cells<=(\d+) frames<=(\d+)", self.ok("check", path))
        require(found, f"no estimate from {self.show(['check', path])}")
        return tuple(map(int, found.groups()))

    def _use(self, pattern, *args):
        accepted, text = self.call(*args)
        if not accepted:
            return None
        found = re.search(pattern + r"=(\d+) work=(\d+) cells=(\d+) frames=(\d+)", text)
        require(found, f"unreadable answer from {self.show(args)}: {text[:160]}")
        return Use(*map(int, found.groups()))

    def funding(self, path, cells):
        return self._use("minimum draw", "funding", path, cells)

    def run(self, path, steps, cells, frames):
        return self._use("grant", "run", path, steps, cells, frames)

    def drops(self, path, steps=AMPLE[0], cells=AMPLE[1], frames=AMPLE[2]):
        text = self.ok("trace", path, steps, cells, frames)
        return [Drop(int(n), int(c), json.loads(words)) for n, c, words in
                re.findall(r"drop length=(\d+) capacity=(\d+) words=(\S+)", text)]

    def words(self, path):
        return [d.words for d in self.drops(path)]

    def rows(self, path, start=0):
        text = self.ok("explore", path, start)
        rows = []
        for line in text.splitlines():
            found = re.match(r"cells=(\d+)\.\.(\d+|inf) (.*)", line)
            if not found:
                continue
            lo, hi, rest = found.groups()
            hi = None if hi == "inf" else int(hi)
            use = re.match(r"draw=(\d+) work=(\d+) peak=(\d+) frames=(\d+) drops=(\S+)", rest)
            if use:
                rows.append(Row(int(lo), hi, True, *map(int, use.groups()[:4]),
                                json.loads(use.group(5))))
            else:
                require(rest.startswith("need "), f"unreadable row: {line}")
                rows.append(Row(int(lo), hi, False, None, None, None, None, None))
        require(rows, f"no rows from {self.show(['explore', path, start])}")
        return rows

    def verify(self, path, steps, cells, frames, drops=None):
        accepted, text = self.call("verify", path, steps, cells, frames, *observation(drops))
        return accepted

    def least(self, path, steps, frames, drops=None):
        accepted, text = self.call("require", path, steps, frames, *observation(drops))
        if not accepted:
            return None
        found = re.search(r"minimum cells=(\d+)", text)
        require(found, f"unreadable answer from require: {text[:160]}")
        return int(found.group(1))

    def listing(self, path):
        """Map each definition in a library to the line `check` prints for it."""
        return {line.split()[1]: line for line in self.ok("check", path).splitlines()
                if line.split()[:1] and line.split()[0] in ("word", "loan", "stream", "proc")}


def observation(drops):
    if drops is None:
        return []
    return ["--drops", *(",".join(map(str, words)) or "-" for words in drops)]


def pushes(name, words):
    return "".join(f" push {name} {w};" for w in words)


# ---------------------------------------------------------------------------
# Shared programs

# Works with 8 cells, fails with 9, works with 13, fails with 14, works from 22.
# It contains one helper, one kernel, one stream and one procedure.
MIXED = """
fn twice(word x) returns word steps infer ensures result == x + x { return x + x; }
fn bump(mut array a, word k) returns word steps infer {
  let t = 0;
  for x in a { set x = x + k; set t = t + x; }
  return t;
}
stream evens(mut array dst, array src) steps infer {
  for x in src { if x % 2 == 0 { emit dst x; } }
}
proc grow(array a, word w) { reserve a w upto 8 { fill a 7; } else { } }
pool {
  array a; push a 1; push a 2; push a twice(3);
  word t = 0;
  call bump(a, 10) into t;
  array out;
  call evens(out, a) upto 8 { } else { }
  call grow(out, 3);
  push out t;
  drop a; drop out; drop t;
}
"""

# Funded at every size from its minimum, dearest where the request is refused.
DEAR = """
pool {
  array a;
  push a 1;
  word w = 0;
  reserve a 4 { fill a 7; } else { repeat 30 { set w = w + 1; } }
  drop a;
  drop w;
}
"""

# Three behaviours by size: nothing appended, two words, six words.
RETRY = """
pool {
  array a;
  push a 1;
  reserve a 6 { fill a 7; } else { reserve a 2 { fill a 5; } else { } }
  drop a;
}
"""

SCORE = """
fn score(word input) returns word steps infer ensures result <= 15 {
  let x = input;
  let total = 0;
  repeat 10 {
    if x == 0 { break; }
    set total = total + x % 10;
    set x = x / 10;
  }
  return min(total, 15);
}
"""

CODEC = """
fn encode(mut array buf, word previous) steps infer {
  for sample in buf { set sample = sample - previous; set previous = previous + sample; }
}
fn decode(mut array buf, word previous) steps infer {
  for delta in buf { set delta = previous + delta; set previous = delta; }
}
"""


# ---------------------------------------------------------------------------
# Accounting

@law("accounting")
def funding_is_exact(t):
    """The draw `funding` reports admits the run, one step or one frame less does
    not, and spare steps or frames change nothing. Checked on three paths of
    one program."""
    path = t.file("mixed.lor", MIXED)
    sizes = [r.lo for r in t.rows(path) if r.funded] + [1000]
    require(len(sizes) >= 4, "test program lost its three funded thresholds")
    for cells in sizes:
        need = t.funding(path, cells)
        require(need, f"explore says {cells} cells are funded, funding disagrees")
        ran = t.run(path, need.draw, cells, need.frames)
        require(ran == need, f"at {cells} cells run reports {ran}, funding {need}")
        require(t.run(path, need.draw + 1000, cells, need.frames + 3) == need,
                f"at {cells} cells spare steps or frames changed the run")
        require(t.run(path, need.draw - 1, cells, need.frames) is None,
                f"at {cells} cells admitted with {need.draw - 1} of {need.draw} steps")
        require(need.frames > 0 and t.run(path, need.draw, cells, need.frames - 1) is None,
                f"at {cells} cells admitted with one frame too few")


@law("accounting")
def estimate_covers_every_pool(t):
    """The unconditional estimate is at least the exact need at every pool size,
    admits a run on its own, and `check FILE S C F` flips exactly at it."""
    programs = {"mixed.lor": MIXED}
    for word in (0, 7, MASK):
        programs[f"score{word}.lor"] = SCORE + f"pool {{ array out; push out score({word}); drop out; }}"
    for name, source in programs.items():
        path = t.file(name, source)
        steps, cells, frames = t.estimate(path)
        for row in t.rows(path):
            if row.funded:
                require(row.draw <= steps and row.peak <= cells and row.frames <= frames,
                        f"{name}: at {row.lo} cells the run needs more than the estimate")
        require(t.run(path, steps, cells, frames), f"{name}: the estimate does not admit a run")
        t.ok("check", path, steps, cells, frames)
        t.no("check", path, steps - 1, cells, frames)
        t.no("check", path, steps, cells - 1, frames)
        if frames:
            t.no("check", path, steps, cells, frames - 1)


@law("accounting")
def estimates_compose(t):
    """For any two closed blocks in sequence the step estimate is at most the sum
    of their separate estimates and at least the larger one, the cell
    estimate is at most the sum, and the frame estimate is the larger one."""
    library = """
fn pairs(mut array a) steps infer { for i in 0 .. len(a) { for j in 0 .. len(a) { } } }
stream evens(mut array dst, array src) steps infer { for x in src { if x % 2 == 0 { emit dst x; } } }
proc grow(array a, word w) { reserve a w upto 8 { fill a 7; } else { } }
"""
    blocks = {
        "kernel": "array a; push a 1; push a 2; call pairs(a); drop a;",
        "pushes": "array big; repeat 200 { push big 0; } drop big;",
        "stream": "array src; push src 2; push src 4; array out; call evens(out, src) upto 8 { } else { } drop src; drop out;",
        "procedure": "array g; call grow(g, 3); drop g;",
    }
    def estimate(name, body):
        return t.estimate(t.file(name + ".lor", library + f"pool {{ {body} }}"))
    alone = {name: estimate(name, body) for name, body in blocks.items()}
    for first in blocks:
        for second in blocks:
            if first == second:
                continue
            steps, cells, frames = estimate(f"{first}_{second}", blocks[first] + " " + blocks[second])
            (s1, c1, f1), (s2, c2, f2) = alone[first], alone[second]
            where = f"{first} then {second}"
            require(max(s1, s2) <= steps <= s1 + s2, f"{where}: {steps} steps for parts of {s1} and {s2}")
            require(cells <= c1 + c2, f"{where}: {cells} cells for parts of {c1} and {c2}")
            require(frames == max(f1, f2), f"{where}: {frames} frames for parts of {f1} and {f2}")


@law("accounting")
def cells_return_and_peaks_compose(t):
    """A block that drops what it allocates can run again in the same cells, its
    work adds up linearly, and each array kept alive alongside adds the same
    amount to the peak: what one array holds, which is at least its capacity."""
    block = "array a;" + pushes("a", range(5)) + " drop a;"
    once = t.file("once.lor", f"pool {{ {block} }}")
    single = t.funding(once, AMPLE[1])
    uses = []
    for count in (1, 2, 3):
        path = t.file(f"reuse{count}.lor", f"pool {{ repeat {count} {{ {block} }} }}")
        uses.append(t.funding(path, AMPLE[1]))
        require(uses[-1].peak == single.peak,
                f"{count} rounds peak at {uses[-1].peak} cells, one block at {single.peak}")
        require(t.least(path, AMPLE[0], AMPLE[2]) == t.least(once, AMPLE[0], AMPLE[2]),
                f"{count} rounds need a different pool than one block")
    step = uses[1].work - uses[0].work
    require(step > 0 and uses[2].work - uses[1].work == step,
            f"work is not linear in the repeat count: {[u.work for u in uses]}")
    peaks = [single.peak]
    for count in (2, 3):
        names = [f"a{i}" for i in range(count)]
        live = t.file(f"live{count}.lor", "pool {" + "".join(
            f" array {n};{pushes(n, range(5))}" for n in names) + "".join(f" drop {n};" for n in names) + " }")
        peaks.append(t.funding(live, AMPLE[1]).peak)
    held = peaks[1] - peaks[0]
    require(peaks[2] - peaks[1] == held, f"peaks with 1, 2, 3 live arrays are not evenly spaced: {peaks}")
    require(t.drops(once)[0].capacity <= held <= single.peak,
            f"a live array holds {held} cells, outside its capacity and its own peak")


@law("accounting")
def frames_follow_nesting(t):
    """Frames measure call depth. A deeper chain needs more, two calls in a row
    need no more than one, and word helpers need none."""
    procs = ("proc p1(array a) { push a 1; }\nproc p2(array a) { call p1(a); }\n"
             "proc p3(array a) { call p2(a); }\n")
    def frames(name, body):
        return t.funding(t.file(name, procs + f"pool {{ array a; {body} drop a; }}"), AMPLE[1]).frames
    depth = [frames(f"depth{k}.lor", f"call p{k}(a);") for k in (1, 2, 3)]
    require(depth[0] < depth[1] < depth[2], f"frames do not grow with depth: {depth}")
    require(frames("twice.lor", "call p1(a); call p1(a);") == depth[0],
            "two calls in a row need more frames than one")
    words = t.file("words.lor", SCORE + "pool { array out; push out score(5); push out score(score(77)); drop out; }")
    require(t.funding(words, AMPLE[1]).frames == 0, "a word helper took a frame")


# ---------------------------------------------------------------------------
# Behaviour across pool sizes

@law("pool size")
def refusal_preserves_and_charges(t):
    """A refused reservation leaves contents, length and capacity as they were,
    allocates nothing, and still costs steps."""
    body = "array a;" + pushes("a", (1, 2, 3))
    asked = t.file("asked.lor", f"pool {{ {body} reserve a 5 {{ fill a 9; }} else {{ }} drop a; }}")
    plain = t.file("plain.lor", f"pool {{ {body} drop a; }}")
    rows = [r for r in t.rows(asked) if r.funded]
    kept, grown = [[1, 2, 3]], [[1, 2, 3] + [9] * 5]
    require(all(r.drops in (kept, grown) for r in rows), "a refusal changed the array")
    refused = [r for r in rows if r.drops == kept]
    require(refused and rows[-1].drops == grown, "test program lost its refused or granted case")
    cells = refused[0].lo
    with_request, without = t.funding(asked, cells), t.funding(plain, cells)
    require(with_request.work > without.work, "a refused reservation was free")
    require(with_request.peak == without.peak, "a refused reservation allocated cells")
    require(t.drops(asked, AMPLE[0], cells, AMPLE[2]) == t.drops(plain, AMPLE[0], cells, AMPLE[2]),
            "a refusal changed length or capacity")


@law("pool size")
def explore_matches_every_size(t):
    """The table from `explore` is contiguous, ends at infinity, agrees with
    `funding` at every single cell count, including where more memory fails,
    and lists the arrays `trace` shows being dropped."""
    path = t.file("mixed.lor", MIXED)
    rows = t.rows(path)
    require(rows[0].lo == 0 and rows[-1].hi is None, "table does not span 0..inf")
    require(all(a.hi + 1 == b.lo for a, b in zip(rows, rows[1:])), "table has a gap or overlap")
    require(any(a.funded and not b.funded for a, b in zip(rows, rows[1:])),
            "test program is no longer non-monotone")
    for cells in range(rows[-1].lo + 3):
        row = next(r for r in rows if r.lo <= cells and (r.hi is None or cells <= r.hi))
        need = t.funding(path, cells)
        require((need is not None) == row.funded, f"funding and explore disagree at {cells} cells")
        require(need is None or need == Use(row.draw, row.work, row.peak, row.frames),
                f"at {cells} cells explore says {row[3:7]}, funding {need}")
    for row in rows:
        if row.funded:
            traced = [d.words for d in t.drops(path, row.draw, row.lo, row.frames)]
            require(traced == row.drops, f"at {row.lo} cells trace drops {traced}, explore {row.drops}")


@law("pool size")
def header_means_every_larger_pool(t):
    """A header, like `verify`, is accepted only if its budget and its deliveries
    hold at the stated size and at every larger one."""
    path = t.file("mixed.lor", MIXED)
    rows = t.rows(path)
    last = rows[-1]
    for row, after in zip(rows, rows[1:]):
        if row.funded and not after.funded:
            t.no("check", t.file("early.lor", with_header(MIXED, row.draw, row.lo, row.frames)))
    t.ok("check", t.file("exact.lor", with_header(MIXED, last.draw, last.lo, last.frames, last.drops)))
    t.no("check", t.file("small.lor", with_header(MIXED, last.draw, last.lo - 1, last.frames)))
    other = next(r.drops for r in rows if r.funded and r.drops != last.drops)
    t.no("check", t.file("data.lor", with_header(MIXED, last.draw, last.lo, last.frames, other)))

    # Every size is funded here, and the small pools are the expensive ones.
    dear = t.file("dear.lor", DEAR)
    tail = [r for r in t.rows(dear) if r.funded]
    start, steps, frames = tail[0].lo, max(r.draw for r in tail), max(r.frames for r in tail)
    require(tail[-1].draw < steps, "test program lost its expensive small pools")
    require(t.verify(dear, steps, start, frames), "the largest draw in the range was refused")
    require(not t.verify(dear, steps - 1, start, frames), "one step less than the largest draw passed")
    require(not t.verify(dear, tail[-1].draw, start, frames),
            "a budget that only fits large pools passed for all of them")
    t.ok("check", t.file("dear_header.lor", with_header(DEAR, steps, start, frames)))
    t.no("check", t.file("dear_short.lor", with_header(DEAR, steps - 1, start, frames)))
    for cells in range(start, tail[-1].lo + 3):
        require(t.run(dear, steps, cells, frames), f"verified budget fails at {cells} cells")
    require(f"cells>={start} draw={steps} frames={frames}" in t.ok("explore", dear, start),
            "explore does not report the largest draw as the uniform budget")


@law("pool size")
def require_is_least(t):
    """`require` returns the least size from which every pool fits the given
    steps, frames and deliveries, as read off the full table."""
    path = t.file("dear.lor", DEAR)
    rows = t.rows(path)
    def expected(steps, drops=None):
        best = None
        for row in reversed(rows):
            if not row.funded or row.draw > steps or (drops is not None and row.drops != drops):
                break
            best = row.lo
        return best
    frames = max(r.frames for r in rows if r.funded)
    draws = sorted({r.draw for r in rows if r.funded})
    require(len(draws) >= 2, "test program lost its two price levels")
    for steps in sorted({d + k for d in draws for k in (-1, 0)}):
        require(t.least(path, steps, frames) == expected(steps),
                f"require with {steps} steps says {t.least(path, steps, frames)}, table {expected(steps)}")
    final = rows[-1].drops
    require(t.least(path, draws[-1], frames, final) == expected(draws[-1], final) == rows[-1].lo,
            "require with deliveries does not wait for the size that delivers them")


@law("pool size")
def compare_sees_every_size(t):
    """`compare` reports equal deliveries exactly when the two tables agree from
    the given size up, and ignores differences in cost."""
    base = t.file("base.lor", RETRY)
    rows = [r for r in t.rows(base) if r.funded]
    require(len({json.dumps(r.drops) for r in rows}) == 3, "test program lost its three behaviours")
    start, last = rows[0].lo, rows[-1].lo
    dearer = t.file("dearer.lor", RETRY.replace("array a;", "word z = 0; set z = z + 1; drop z;\n  array a;"))
    require("same drops" in t.ok("compare", base, dearer, start), "a cost-only change was reported")
    middle = t.file("middle.lor", RETRY.replace("fill a 5", "fill a 4"))
    answer = t.no("compare", base, middle, start)
    found = re.search(r"at (\d+) cells", answer)
    require(found and start <= int(found.group(1)) < last, f"no counterexample size in: {answer[:120]}")
    require("same drops" in t.ok("compare", base, middle, last),
            "a difference below the given size was reported")


# ---------------------------------------------------------------------------
# Arrays in a pool

@law("arrays")
def array_commands_read_and_remove_in_order(t):
    """Reads bind the word at a valid index and take the other arm at the
    length, visits see a prefix in order, pops return pushes in reverse
    including a zero, and removing words never gives capacity back."""
    source = """
pool {
  array a; push a 10; push a 0; push a 30;
  array report;
  if read r0 = a[0] { push report r0; } else { push report 900; }
  if read r2 = a[2] { push report r2; } else { push report 900; }
  if read r3 = a[3] { push report r3; } else { push report 901; }
  for v in a upto 2 { push report v; }
  for w in a upto 9 { push report w; }
  if pop p1 = a { push report p1; } else { push report 902; }
  if pop p2 = a { push report p2; } else { push report 902; }
  if pop p3 = a { push report p3; } else { push report 902; }
  if pop p4 = a { push report p4; } else { push report 902; }
  push a 7; push a 8; trim a; trim a; trim a;
  push report len(a);
  drop a; drop report;
}
"""
    first, report = t.drops(t.file("commands.lor", source))
    require(report.words == [10, 30, 901, 10, 0, 10, 0, 30, 30, 0, 10, 902, 0],
            f"array commands reported {report.words}")
    require(first.words == [] and first.capacity >= 3,
            f"the emptied array has {first.words} and capacity {first.capacity}")


@law("arrays")
def cancelled_reservation_keeps_its_space(t):
    """After a granted request for four slots is cancelled, four pushes fit
    without any new cells, and a fifth does not."""
    def peak(name, extra):
        source = ("pool { array a; push a 1; reserve a 4 { cancel a;" + pushes("a", range(2, 2 + extra))
                  + " } else { } drop a; }")
        path = t.file(name, source)
        dropped = t.drops(path)[0]
        require(dropped.words == list(range(1, 2 + extra)), f"{name} dropped {dropped.words}")
        return t.funding(path, AMPLE[1]).peak, dropped.capacity
    idle, capacity = peak("cancel.lor", 0)
    require(capacity >= 5, f"a cancelled request for 4 slots left capacity {capacity}")
    require(peak("four.lor", 4)[0] == idle, "pushes into cancelled space took new cells")
    require(peak("five.lor", 5)[0] > idle, "test lost its teeth: a fifth push was also free")


@law("frontends")
def two_notations_one_machine(t):
    """A named pool and the same program in structural notation have the same
    cell thresholds, peaks and deliveries at every size."""
    structural = """
fn main() {
  new;
  push 1;
  reserve 6;
  match {
    left { fill 7; }
    right { reserve 2; match { left { fill 5; } right { } } }
  }
  drop;
}
"""
    def shape(rows):
        merged = []
        for row in rows:
            entry = (row.funded, row.peak, row.drops)
            if not merged or merged[-1][1] != entry:
                merged.append((row.lo, entry))
        return merged
    named = shape(t.rows(t.file("named.lor", RETRY)))
    direct = shape(t.rows(t.file("direct.lor", structural)))
    require(len(named) == 4, "test program lost its three behaviours")
    require(named == direct, f"named pool behaves as {named}, structural twin as {direct}")


# ---------------------------------------------------------------------------
# Ownership

TICKETS = """
export Ticket, order, redeem;
linear Ticket = pending;
proc order(array log) returns ((Ticket | array) log) {
  issue log 2;
  match log { left { seal log as Ticket; left log array; } right { right log Ticket; } }
}
proc redeem(Ticket log, word sample) returns (array log) { open log; fill log sample; }
"""

OWNERSHIP = [
    ("an owner dropped in one arm only",
     "pool { array a; word t = 1; if t { push a 4; } else { } drop a; drop t; }",
     "pool { array a; word t = 1; if t { drop a; } else { } drop t; }"),
    ("an owner dropped twice",
     "pool { array a; drop a; }",
     "pool { array a; drop a; drop a; }"),
    ("an owner never dropped",
     "pool { array a; array b; drop a; drop b; }",
     "pool { array a; array b; drop a; }"),
    ("an owner used after it moved into a pair",
     "pool { array a; array b; pack a b as p; unpack p as a b; drop a; drop b; }",
     "pool { array a; array b; pack a b as p; push a 1; unpack p as a b; drop a; drop b; }"),
    ("a ticket filled twice",
     "pool { array a; issue a 2; match a { left { fill a 5; } right { } } drop a; }",
     "pool { array a; issue a 2; match a { left { fill a 5; fill a 5; } right { } } drop a; }"),
    ("a ticket left unresolved",
     "pool { array a; issue a 2; match a { left { cancel a; } right { } } drop a; }",
     "pool { array a; issue a 2; match a { left { } right { } } drop a; }"),
    ("one owner passed for two parameters",
     "proc two(array x, array y) { push x 1; push y 2; }\n"
     "pool { array a; array b; call two(a, b); drop a; drop b; }",
     "proc two(array x, array y) { push x 1; push y 2; }\n"
     "pool { array a; array b; call two(a, a); drop a; drop b; }"),
    ("an array changed while it is being visited",
     "pool { array a; push a 1; word n = 0; for x in a upto 4 { set n = n + x; } drop a; drop n; }",
     "pool { array a; push a 1; word n = 0; for x in a upto 4 { push a x; } drop a; drop n; }"),
    ("a kernel target lent again as its own reader",
     "fn add(mut array a, array r) steps infer { let k = len(r); for x in a { set x = x + k; } }\n"
     "pool { array a; array b; push a 1; call add(a, b); drop a; drop b; }",
     "fn add(mut array a, array r) steps infer { let k = len(r); for x in a { set x = x + k; } }\n"
     "pool { array a; array b; push a 1; call add(a, a); drop a; drop b; }"),
    ("a result overwriting a live owner",
     "proc make() returns (array out) { array out; push out 5; }\n"
     "pool { call make(); drop out; }",
     "proc make() returns (array out) { array out; push out 5; }\n"
     "pool { array out; call make(); drop out; }"),
    ("a sealed ticket opened outside its module",
     'use "tickets.lorlib";\n'
     "pool { array log; call order(log); match log { left { call redeem(log, 5); } right { } } drop log; }",
     'use "tickets.lorlib";\n'
     "pool { array log; call order(log); match log { left { open log; fill log 5; } right { } } drop log; }"),
]


@law("ownership")
def owners_are_linear(t):
    """Each ownership mistake in the table above is rejected by `check`, and the
    same program without the one mistaken statement is accepted."""
    t.file("tickets.lorlib", TICKETS)
    failures = []
    for index, (mistake, valid, mutant) in enumerate(OWNERSHIP):
        accepted, text = t.call("check", t.file(f"valid{index}.lor", valid))
        if not accepted:
            failures.append(f"the valid twin of '{mistake}' is rejected: {text[:100]}")
        accepted, text = t.call("check", t.file(f"mutant{index}.lor", mutant))
        if accepted:
            failures.append(f"accepted {mistake}")
        elif VERBOSE:
            print(f"      {mistake}: {text.splitlines()[0][:150]}")
    require(not failures, "; ".join(failures))


# ---------------------------------------------------------------------------
# Words

def word_cases():
    cases = [
        (MASK, 1, "x + y", 0), (0, 1, "x - y", MASK), (65536, 65536, "x * y", 0),
        (0x10001, 0x10001, "x * y", (0x10001 ** 2) & MASK),
        (7, 2, "x / y", 3), (7, 0, "x / y", 0), (7, 0, "x % y", 7), (7, 7, "x % y", 0),
        (1, 31, "x << y", 2**31), (1, 32, "x << y", 0), (3, 31, "x << y", 2**31),
        (MASK, 31, "x >> y", 1), (MASK, 33, "x >> y", 0),
        (5, 0, "-x", MASK - 4), (5, 0, "~x", MASK - 5), (5, 0, "!x", 0), (0, 0, "!x", 1),
        (3, 5, "x < y", 1), (5, 5, "x < y", 0), (5, 5, "x <= y", 1), (5, 3, "x >= y", 1),
        (MASK, 0, "x > y", 1), (3, 5, "x != y", 1), (3, 3, "x == y", 1),
        (3, 5, "min(x, y)", 3), (3, 5, "max(x, y)", 5),
        (0, 5, "select(x, y, 9)", 9), (2, 5, "select(x, y, 9)", 5),
        (6, 3, "x & y", 2), (6, 3, "x | y", 7), (6, 3, "x ^ y", 5),
        (2, 3, "1 + x * y", 7), (2, 3, "1 << x + y", 32), (6, 3, "x & y == 2", 1),
        (10, 3, "x - y - 2", 5), (100, 5, "x / y / 2", 10), (1, 2, "x - y + 1", 0),
        (0, 0, "0xffffffff + 1", 0), (0, 0, "0x10 + 010", 26),
    ]
    return cases


@law("quotas")
def repeated_fee_matches_one_aggregate_debit(t):
    """A fixed fee is payable for exactly the fully funded visits.
    The aggregate payment leaves the same balance at every storage size
    with room for the temporary share and the output array."""
    visits = 4096
    for fee in (0, 1, 2, 7, 1 << 20, MASK):
        last = visits * fee
        for grant in sorted({0, 1, MASK, fee - 1, fee, fee + 1, last - 1, last, last + 1}):
            if not 0 <= grant <= MASK:
                continue
            paid = fee * min(visits, grant // fee) if fee else 0

            def source(count, cost):
                return f"""pool with (quota(Fuel) q = {grant}) {{
                  array result;
                  repeat {count} {{ if split q {cost} as fee {{ spend fee; }} else {{}} }}
                  push result q.balance; drop result;
                }}"""

            loop = t.file("loop.lor", source(visits, fee))
            once = t.file("once.lor", source(1, paid))
            t.ok("compare", loop, once, 3)
            t.ok("portable", loop, "--spends", f"Fuel={paid}")
            t.ok("verify", loop, *AMPLE, "--drops", grant - paid, "--spends", f"Fuel={paid}")


@law("quotas")
def quota_debits_use_word_arithmetic(t):
    """Split amounts follow the same 32-bit operators as word programs.
    A known debit and the returned balance add up to the grant before
    and after linking."""
    for index, (x, y, expression, amount) in enumerate(word_cases()):
        path = t.file(f"debit{index}.lor", f"""pool with (quota(Fuel) q = {MASK}) {{
          word x = {x};
          word y = {y};
          if split q ({expression}) as debit {{ spend debit; }} else {{}}
          array result;
          push result q.balance;
          drop result;
          drop x;
          drop y;
        }}""")
        t.ok("portable", path, "--spends", f"Fuel={amount}")
        t.ok("verify", path, *AMPLE, "--drops", MASK - amount, "--spends", f"Fuel={amount}")
        t.no("portable", path, "--spends", f"Fuel={amount ^ 1}")


@law("procedure facts")
def debit_then_credit_composes_across_calls(t):
    """The second debit first uses the credit returned by the first
    call. Whatever is left of either side adjusts the original balance."""
    def adjust(name, debit, credit):
        return f"""proc {name}(array a)
          ensures a.length == a.length - {debit} + {credit} {{
          repeat {debit} {{ if pop x = a {{}} }}
          repeat {credit} {{ push a 7; }}
        }}"""

    for d, g, k, h in [(0, 0, 0, 0), (2, 3, 2, 0), (4, 1, 5, 1), (3, 2, 2, 4),
                       (200, 100, 200, 100), (500, 600, 100, 2), (2000, 5, 7, 1)]:
        take = d + max(0, k - g)
        give = h + max(0, g - k)
        t.file("adjust.lorlib", "export firstEdit, secondEdit;\n" +
               adjust("firstEdit", d, g) + "\n" + adjust("secondEdit", k, h))
        source = f"""use "adjust.lorlib"; export both;
          proc both(array a) ensures a.length == a.length - {take} + {give} {{
            call firstEdit(a); call secondEdit(a);
          }}"""
        t.ok("check", t.file("compose.lorlib", source))
        for a, b in [(take + 1, give), (take, give + 1)]:
            bad = source.replace(f"- {take} + {give}", f"- {a} + {b}")
            error = t.no("check", t.file("false.lorlib", bad))
            require("cannot prove ensures" in error, f"wrong rejection for {bad}")
        for start in sorted({0, max(0, take - 1), take, take + 1}):
            path = t.file("sizes.lor", f"""use "compose.lorlib";
              pool {{ array out; repeat {start} {{ push out 7; }}
                call both(out); drop out; }}""")
            after = max(0, start - d) + g
            want = max(0, after - k) + h
            require(t.words(path) == [[7] * want], f"incorrect result starting from {start}")


@law("quotas")
def word_guards_preserve_the_payment_schedule(t):
    """Equivalent word tests charge the same grants. A late change
    of branch or a subtraction that always wraps must remain visible."""
    for start, tests, calls, slots in [
        (1100, ["c.balance", "c.balance > 0", "0 < c.balance", "c.balance >= 1",
                "1 <= c.balance", "c.balance != 0", "!(c.balance == 0)",
                "!!c.balance", "select(c.balance, 1, 0)"], 1100, 5),
        (1100, ["c.balance - 4", "c.balance != 4", "4 < c.balance"], 1096, 5),
        (1100, ["c.balance - 1101", "c.balance + 2", "c.balance != 1101"], 1100, 0),
        (3200, ["c.balance - 1153", "c.balance > 1153"], 2047, 1),
        (MASK, ["c.balance + 2", f"c.balance != {MASK - 1}"], 1, 5),
    ]:
        for guard in tests:
            path = t.file("guard.lor", f"""pool with (quota(Calls) c = {start}, quota(Slots) s = 5) {{
              repeat 2048 {{
                if {guard} {{ if split c 1 as x {{ spend x; }} else {{}} }}
                else {{ if split s 1 as y {{ spend y; }} else {{}} }}
              }}
            }}""")
            expected = f"Calls={calls},Slots={slots}"
            t.ok("portable", path, "--spends", expected)
            t.ok("verify", path, 30000, 3, 0, "--spends", expected)
            t.no("portable", path, "--spends", f"Slots={slots ^ 1}")


@law("quotas")
def resource_summary_is_independent_of_field_order(t):
    """A sealed type shows the possible quota names once, fixed cell
    bounds and array presence. Replacement still checks the layout."""
    source = """export Outer;
    linear Hidden = (quota(Z),array);
    linear Outer = ((quota(A),Hidden) | quota(Z));"""
    old = t.file("old.lorlib", source)
    other = t.file("other.lorlib", source.replace("quota(A),Hidden", "Hidden,quota(A)"))
    expected = "linear Outer\n  resources fixed=1..3 arrays=yes quotas=[A,Z]"
    for library in (old, other):
        require(t.ok("interface", library) == "linear Outer", "default interface leaked details")
        require(t.ok("interface", library, "--resources") == expected, "wrong resource summary")
    t.no("check", other, "--against", old)
    t.no("interface", old, "--resources", "--resources")
    t.no("check", old, "--resources")
    t.no("interface", t.file("pool.lor", "pool {}"), "--resources")


@law("words")
def word_arithmetic_is_one_language(t):
    """Expressions at the 32-bit edges, one per documented rule of arithmetic and
    precedence, give the documented value, and the same value in a pool, a
    helper, a kernel and a stream."""
    cases = word_cases()
    expected = [value for *_, value in cases]
    inline = "pool { array out; word x = 0; word y = 0;" + "".join(
        f" set x = {x}; set y = {y}; push out {e};" for x, y, e, _ in cases) + " drop out; drop x; drop y; }"
    helper = "".join(f"fn h{i}(word x, word y) returns word steps infer {{ return {e}; }}\n"
                     for i, (_, _, e, _) in enumerate(cases))
    helper += "pool { array out;" + "".join(
        f" push out h{i}({x}, {y});" for i, (x, y, _, _) in enumerate(cases)) + " drop out; }"
    kernel = "".join(f"fn k{i}(mut array a, word x, word y) returns word steps infer {{ return {e}; }}\n"
                     for i, (_, _, e, _) in enumerate(cases))
    kernel += "pool { array out; array a; word r = 0;" + "".join(
        f" call k{i}(a, {x}, {y}) into r; push out r;" for i, (x, y, _, _) in enumerate(cases)
    ) + " drop out; drop a; drop r; }"
    stream = "".join(f"stream s{i}(mut array dst, word x, word y) steps infer {{ emit dst {e}; }}\n"
                     for i, (_, _, e, _) in enumerate(cases))
    stream += "pool { array out;" + "".join(
        f" call s{i}(out, {x}, {y}) upto 1 {{ }} else {{ }}" for i, (x, y, _, _) in enumerate(cases)
    ) + " drop out; }"
    failures = []
    for context, source in (("pool", inline), ("helper", helper), ("kernel", kernel), ("stream", stream)):
        got = t.words(t.file(f"{context}.lor", source))[0]
        wrong = [f"{e} at x={x}, y={y} gives {g}, expected {v}"
                 for (x, y, e, v), g in zip(cases, got) if g != v]
        if len(got) != len(expected):
            wrong.append(f"{len(got)} results for {len(expected)} expressions")
        failures += [f"in a {context}: {w}" for w in wrong[:3]]
    require(not failures, "; ".join(failures))


@law("words")
def exact_claims_respect_wrapping(t):
    """A published formula is accepted when the documented rules prove it,
    directly or through a callee's published formula, and rejected when it
    holds only for integers that never wrap."""
    def claim(formula, body, params="word x, word y"):
        return f"fn f({params}) returns word steps infer ensures result == {formula} {{ {body} }}\n"
    remaining = claim("select(x, x - 1, 0)", "if x == 0 { return 0; } return x - 1;", "word x")
    accepted = [
        remaining,
        claim("y + x", "return x + y;"),
        remaining.replace("fn f(", "fn g(") + claim("select(x, x - 1, 0) + 1", "return g(x) + 1;", "word x"),
    ]
    rejected = [
        claim("select(x, x - 1, 0)", "return x - 1;", "word x"),
        claim("x", "return (x * 2) / 2;", "word x"),
        claim("x", "return (x + y) / 2 * 2 - y;"),
    ]
    for index, source in enumerate(accepted):
        t.ok("check", t.file(f"true{index}.lorlib", source))
    for index, source in enumerate(rejected):
        t.no("check", t.file(f"false{index}.lorlib", source))


@law("words")
def ranges_are_tight_and_opaque(t):
    """A published range is accepted at the true bound and rejected one below,
    accounts for wrap-around, and is all a caller may assume."""
    def helper(bound, body, name="cap"):
        return f"fn {name}(word x) returns word steps infer ensures result <= {bound} {{ return {body}; }}\n"
    t.ok("check", t.file("at.lorlib", helper(7, "min(x, 7)")))
    t.no("check", t.file("below.lorlib", helper(6, "min(x, 7)")))
    t.ok("check", t.file("plus.lorlib", helper(8, "min(x, 7) + 1")))
    t.no("check", t.file("wraps.lorlib", helper(7, "min(x, 7) - 1")))
    def caller(bound):
        return (helper(15, "min(x, 7)") +
                f"fn two(word a, word b) returns word steps infer ensures result <= {bound} "
                "{ return cap(a) + cap(b); }\n")
    t.ok("check", t.file("published.lorlib", caller(30)))
    t.no("check", t.file("hidden.lorlib", caller(29)))


@law("words")
def helper_control_flow(t):
    """`repeat`, `break`, `next` and early exits compute what a plain
    reimplementation computes, at boundary inputs."""
    odd = """
fn oddBits(word input) returns word steps infer {
  let x = input;
  let count = 0;
  let visits = 0;
  repeat 32 {
    if x == 0 { break; }
    set visits = visits + 1;
    if x % 2 == 0 { set x = x >> 1; next; }
    set count = count + 1;
    set x = x >> 1;
  }
  return count * 100 + visits;
}
"""
    inputs = [0, 1, 7, 19, 999, 0x80000000, 1234567890, MASK]
    def score(word):
        return min(sum(int(d) for d in str(word)[::-1][:10]), 15)
    def odd_bits(word):
        return bin(word).count("1") * 100 + word.bit_length()
    source = SCORE + odd + "pool { array out;" + "".join(
        f" push out score({w}); push out oddBits({w});" for w in inputs) + " drop out; }"
    got = t.words(t.file("flow.lor", source))[0]
    want = [f(w) for w in inputs for f in (score, odd_bits)]
    require(got == want, f"helpers returned {got}, expected {want}")


@law("prices")
def public_prices_survive_private_discounts(t):
    """Public budgets compose through calls. Smaller implementation prices
    remain visible to the reviewer without changing replacement obligations."""
    source = """
        fn ident(word x) returns word budget steps 20 ensures result == x { return x; }
        fn nested(word x) returns word steps infer { return ident(x); }
        fn move(mut array a) budget steps 8*n + 2 { for x in a { set x = x; } }
        fn both(mut array a) steps infer { call move(a); call move(a); }
        stream copy(mut array dst, array src) budget steps 6*n + 3 width 2*n {
          for x in src { emit dst x; }
        }
        proc run(array a) { call move(a); }
        proc append(array a, array b) { call copy(b, a) upto 2 {} else {} }
    """
    a = t.file("a.lorlib", source)
    b = t.file("b.lorlib", source.replace("return x;", "return x + 0;")
               .replace("set x = x;", "set x = x + 0;").replace("emit dst x;", "emit dst x + 0;"))
    require(t.ok("interface", a) == t.ok("interface", b), "private work changed a public price")
    for f, g in ((a, b), (b, a)):
        t.ok("check", f, "--against", g)
    for name in ("ident", "move", "both", "copy"):
        left, right = (t.ok("price", path, name, 3).splitlines() for path in (a, b))
        require(left[0] == right[0] and left[1:] != right[1:], f"lost price distinction for {name}")
    client = t.file("use.lor", 'use "a.lorlib"; ' + with_header("""
        pool {
          array a; array b; push a nested(5); call both(a); call run(a);
          call append(a, b); drop a; drop b;
        }
    """, *AMPLE, [[5], [5]]))
    t.ok("relink", client, a, b)
    for before, after in [("steps 20", "steps 1"), ("8*n + 2", "n"), ("6*n + 3", "n"),
                          ("width 2*n", "width 0"), ("width 2*n", ""),
                          ("both(mut array a) steps infer", "both(mut array a) budget steps 8*n + 2")]:
        t.no("check", t.file("low.lorlib", source.replace(before, after)))
    for before, after in [("steps 20", "steps 21"), ("8*n + 2", "9*n + 2"),
                          ("6*n + 3", "7*n + 3"), ("width 2*n", "width 3*n")]:
        wide = t.file("wide.lorlib", source.replace(before, after))
        t.ok("check", a, "--against", wide)
        t.no("check", wide, "--against", a)
    inferred = t.file("inferred.lorlib", source.replace("budget steps 20", "steps infer"))
    local = t.file("checked.lorlib", source.replace("budget steps 20", "steps at_most 20"))
    require(t.ok("interface", inferred) == t.ok("interface", local), "local check changed the bill")


@law("prices")
def declared_ceilings_are_tight(t):
    """Whatever price `check` infers can be declared as the ceiling, and one
    step, cell, frame or slot less cannot. Holds for a helper, three kernel
    shapes and a procedure."""
    library = SCORE + CODEC + """
fn pairs(mut array a) steps infer { for i in 0 .. len(a) { for j in 0 .. len(a) { } } }
fn halve(mut array a) returns word steps infer {
  let k = 0;
  repeat bits(len(a)) { set k = k + 1; }
  return k;
}
proc grow(array a, word w) { reserve a w upto 8 { fill a 7; } else { } }
"""
    listing = t.listing(t.file("inferred.lorlib", library))
    def lower(formula):
        found = re.fullmatch(r"(.*?)(?: \+ )?(\d+)", formula)
        require(found and int(found.group(2)) > 0, f"cannot lower the price '{formula}'")
        head, constant = found.group(1), int(found.group(2)) - 1
        return f"{head} + {constant}" if head else str(constant)
    def redeclare(name, clause):
        pattern = (r"(proc " + name + r"\([^)]*\))" if clause.startswith("budget")
                   else r"(fn " + name + r"\(.*?) steps infer")
        changed, count = re.subn(pattern, lambda m: m.group(1) + " " + clause, library, count=1)
        require(count == 1, f"cannot redeclare {name}")
        return t.file(f"{name}.lorlib", changed)
    for name in ("score", "encode", "pairs", "halve"):
        price = re.search(r"steps=(.*?)(?: result<=|$)", listing[name]).group(1)
        t.ok("check", redeclare(name, f"steps at_most {price}"))
        t.no("check", redeclare(name, f"steps at_most {lower(price)}"))
    found = re.search(r"steps<=s\+\((.*)\) cells<=2\*s\+(\d+) frames<=(\d+) n=s\+(\d+)", listing["grow"])
    require(found, f"unreadable procedure ceiling: {listing['grow']}")
    steps, cells, frames, growth = found.group(1), *map(int, found.groups()[1:])
    def budget(steps, cells, frames, growth):
        return redeclare("grow", f"budget steps s + {steps} cells 2*s + {cells} frames {frames} growth {growth}")
    t.ok("check", budget(steps, cells, frames, growth))
    t.no("check", budget(lower(steps), cells, frames, growth))
    t.no("check", budget(steps, cells - 1, frames, growth))
    t.no("check", budget(steps, cells, frames - 1, growth))
    t.no("check", budget(steps, cells, frames, growth - 1))


# ---------------------------------------------------------------------------
# Kernels

@law("kernels")
def kernels_keep_their_promises(t):
    """Decoding undoes encoding, a lent prefix leaves the suffix alone, sorting
    orders a permutation and is idempotent, readers and lengths are
    untouched, and an index outside the array takes the other arm."""
    arrays = [[], [0], [11, 15], [MASK, 2, 2, 0], [5, 4, 3, 2, 1, 0, MASK, 7]]
    source = CODEC + "pool {" + "".join(
        f" array a{i};{pushes(f'a{i}', a)} call encode(a{i}, {p}); call decode(a{i}, {p}); drop a{i};"
        for i, a in enumerate(arrays) for p in (0, 8)) + " }"
    require(t.words(t.file("round.lor", source)) == [a for a in arrays for _ in (0, 8)],
            "decode did not undo encode")
    require(t.words(t.file("anchor.lor", CODEC + "pool { array a; push a 11; push a 15; "
                           "call encode(a, 8); drop a; }")) == [[3, 4]], "encode([11,15], 8) is not [3,4]")

    prefix = CODEC + """
fn encodePrefix(mut array a, word previous) steps infer {
  if index k = 2 in a { call encode(a[0 .. k], previous); }
}
""" + ("pool { array a; push a 11; push a 15; push a 20; push a 30; call encodePrefix(a, 8); drop a;"
       " array b; push b 11; push b 15; call encodePrefix(b, 8); drop b; }")
    require(t.words(t.file("prefix.lor", prefix)) == [[3, 4, 20, 30], [11, 15]],
            "lending a prefix changed the suffix or ran without a valid end")

    t.file("selection-sort.lorlib", (ROOT / "lib/selection-sort.lorlib").read_text())
    sort = 'use "selection-sort.lorlib";\n'
    source = sort + "pool {" + "".join(
        f" array a{i};{pushes(f'a{i}', a)} call selectionSort(a{i}); array b{i};{pushes(f'b{i}', a)}"
        f" call selectionSort(b{i}); call selectionSort(b{i}); drop a{i}; drop b{i};"
        for i, a in enumerate(arrays)) + " }"
    require(t.words(t.file("sort.lor", source)) == [sorted(a) for a in arrays for _ in (1, 2)],
            "sorting is not an ordered permutation, or sorting twice differs")

    probe = """
fn probe(mut array a, array r, word at) returns word steps infer {
  let seen = 0;
  if index i = at in r { load r[i] into seen; } else { set seen = 99; }
  for x in a { set x = x + seen; }
  return seen;
}
"""
    source = probe + ("pool { array a; push a 1; push a 2; array r; push r 40; push r 50; array out; word s = 0;"
                      " call probe(a, r, 1) into s; push out s;"
                      " call probe(a, r, 2) into s; push out s;"
                      " call probe(a, r, 4294967295) into s; push out s;"
                      " drop a; drop r; drop out; drop s; }")
    require(t.words(t.file("probe.lor", source)) == [[1 + 50 + 99 + 99, 2 + 50 + 99 + 99], [40, 50], [50, 99, 99]],
            "a reader changed, a length changed, or an index outside the array was read")


@law("prices")
def kernel_price_is_exact_then_a_ceiling(t):
    """`price` evaluates the formula `check` lists. For a kernel without branches
    the pool is charged that price plus a constant at every length. A kernel
    that can stop early is never charged more, and less when it stops.
    Prices never fall with length."""
    library = CODEC + """
fn clearUntil(mut array a, word stop) steps infer {
  for x in a { if x == stop { break; } set x = 0; }
}
"""
    lib = t.file("price.lor", library)
    def price(name, length):
        return int(re.search(r"steps=(\d+)", t.ok("price", lib, name, length)).group(1))
    listing = t.listing(t.file("price.lorlib", library))
    for name in ("encode", "clearUntil"):
        formula = listing[name].split("steps=")[1]
        require(re.fullmatch(r"(\d+|n|bits|max|[-+*(), ])+", formula), f"unreadable price formula: {formula}")
        for n in range(7):
            listed = eval(formula, {"__builtins__": {}}, {"n": n, "bits": int.bit_length, "max": max})
            require(price(name, n) == listed,
                    f"`price {name} {n}` says {price(name, n)}, the listed formula {formula} gives {listed}")
    def charged(name, words, argument):
        body = "array a;" + pushes("a", words)
        with_call = t.file("with.lor", library + f"pool {{ {body} call {name}(a, {argument}); drop a; }}")
        without = t.file("without.lor", library + f"pool {{ {body} drop a; }}")
        return t.funding(with_call, AMPLE[1]).work - t.funding(without, AMPLE[1]).work
    overhead = {charged("encode", [3] * n, 5) - price("encode", n) for n in range(5)}
    require(len(overhead) == 1, f"encode is charged price plus {sorted(overhead)}, not one constant")
    constant = overhead.pop()
    for words, stop in (([1, 2, 3, 4], 9), ([1, 2, 3, 4], 3), ([1, 2, 3, 4], 1), ([], 0)):
        require(charged("clearUntil", words, stop) <= price("clearUntil", len(words)) + constant,
                f"clearUntil on {words} stopping at {stop} is charged more than its price")
    require(charged("clearUntil", [1, 2, 3, 4], 1) < charged("clearUntil", [1, 2, 3, 4], 9),
            "stopping early costs as much as a full pass")
    for name in ("encode", "clearUntil"):
        prices = [price(name, n) for n in range(7)]
        require(prices == sorted(prices), f"price of {name} falls with length: {prices}")


# ---------------------------------------------------------------------------
# Streams

@law("streams")
def stream_delivery_follows_planned_width(t):
    """A stream call delivers exactly when the words it will actually emit fit
    the limit and the pool. On delivery the destination gains them in order
    and the result is assigned; on refusal neither changes."""
    stream = """
stream evens(mut array dst, array src) returns word steps infer {
  let count = 0;
  for x in src { if x % 2 == 0 { emit dst x; set count = count + 1; } }
  return count;
}
"""
    def table(words, limit):
        source = stream + ("pool { array out; push out 100; push out 0; trim out; array src;"
                           + pushes("src", words) + " word got = 77;"
                           f" call evens(out, src) into got upto {limit} {{ }} else {{ }}"
                           " push out got; drop out; drop src; drop got; }")
        return [r.drops[0] for r in t.rows(t.file(f"s{limit}_{words[0]}.lor", source)) if r.funded]
    refused = [100, 77]
    one = table([1, 3, 4, 5], 1)
    require(one[-1] == [100, 4, 1] and all(d in (refused, [100, 4, 1]) for d in one),
            f"one planned word within limit 1 gives {one}")
    two = table([2, 4, 5, 7], 1)
    require(all(d == refused for d in two), f"two planned words passed limit 1: {two}")
    fits = table([2, 4, 5, 7], 2)
    require(fits[-1] == [100, 2, 4, 2] and all(d in (refused, [100, 2, 4, 2]) for d in fits),
            f"two planned words within limit 2 give {fits}")


@law("streams")
def stream_scans_compose(t):
    """A zip stops at the shorter reader, a merge of sorted readers is sorted,
    nested scans give every pair in order, scans in sequence concatenate, and
    no pass emits more than its published width."""
    library = """
stream zip(mut array dst, array a, array b) steps infer { for x in a, y in b { emit dst x + y; } }
stream merge(mut array dst, array a, array b) steps infer {
  for x in a, y in b prefer x <= y as item { emit dst item; }
}
stream pairs(mut array dst, array a, array b) steps infer {
  for x in a { for y in b { emit dst x * 10 + y; } }
}
stream chain(mut array dst, array a, array b) steps infer {
  for x in a { emit dst x; }
  for y in b { emit dst y; }
}
"""
    a, b = [1, 4, 4, 9], [2, 4, 7]
    names = ["zip", "merge", "pairs", "chain"]
    source = library + "pool { array a;" + pushes("a", a) + " array b;" + pushes("b", b) + "".join(
        f" array d{i}; call {name}(d{i}, a, b) upto 64 {{ }} else {{ }} drop d{i};"
        for i, name in enumerate(names)) + " drop a; drop b; }"
    path = t.file("scans.lor", source)
    got = dict(zip(names, t.words(path)))
    want = {"zip": [x + y for x, y in zip(a, b)], "merge": sorted(a + b),
            "pairs": [x * 10 + y for x in a for y in b], "chain": a + b}
    require(got == want, f"streams emitted {got}, expected {want}")
    for name in names:
        width = int(re.search(r"width=(\d+)", t.ok("price", path, name, max(len(a), len(b)))).group(1))
        require(len(got[name]) <= width, f"{name} emitted {len(got[name])} words, width {width}")


# ---------------------------------------------------------------------------
# Procedures and replacement

@law("prices")
def procedure_ceiling_covers_calls(t):
    """What a call adds to a pool's work, peak cells and frames stays within both
    ceilings `price` prints, at every pool size and several input lengths."""
    procs = ("proc grow(array a) { reserve a 8 { fill a 7; } else { } }\n"
             "proc both(array a) { call grow(a); call grow(a); }\n")
    for name in ("grow", "both"):
        for length in (0, 1, 5):
            body = "array a;" + pushes("a", range(length))
            called = t.file("called.lor", procs + f"pool {{ {body} call {name}(a); drop a; }}")
            plain = t.file("plain.lor", procs + f"pool {{ {body} drop a; }}")
            ceilings = [tuple(map(int, c)) for c in re.findall(
                r"steps<=(\d+) cells<=(\d+) frames<=(\d+)", t.ok("price", called, name, length))]
            require(ceilings, f"no ceiling printed for {name}")
            steps, cells, frames = map(min, zip(*ceilings))
            entry = t.drops(plain)
            held = entry[0].capacity if entry else 0
            for row in t.rows(called):
                base = t.funding(plain, row.lo) if row.funded else None
                if base is None:
                    continue
                where = f"{name} on {length} words in {row.lo} cells"
                require(row.work - base.work <= steps, f"{where} works {row.work - base.work} > {steps}")
                require(row.peak <= max(base.peak, held + cells), f"{where} peaks above its cell ceiling")
                require(row.frames <= base.frames + frames, f"{where} uses more frames than its ceiling")


REPLACEABLE = {
    "word": ("fn w(word x) returns word steps infer ensures result <= 15 { return min(x, 15); }",
             "fn w(word x) returns word steps infer ensures result <= 15 { let t = x; return min(t, 15); }"),
    "kernel": ("fn k(mut array a) steps infer { for x in a { set x = x + 1; } }",
               "fn k(mut array a) steps infer { for x in a { set x = x + 1; set x = x + 0; } }"),
    "stream": ("stream s(mut array dst, array src) steps infer { for x in src { emit dst x; } }",
               "stream s(mut array dst, array src) steps infer { let t = 0; for x in src { set t = x; emit dst t; } }"),
    "procedure": ("proc p(array a, word w) { reserve a 1 { fill a w; } else { } }",
                  "proc p(array a, word w) { set w = w + 1; reserve a 1 { fill a w; } else { } }"),
}


@law("replacement")
def replacement_is_an_order(t):
    """Every library replaces itself. Of two definitions that differ by one extra
    paid statement, the cheaper replaces the dearer and never the reverse,
    for each of the four kinds."""
    for kind, (cheap, dear) in REPLACEABLE.items():
        low, high = t.file(f"{kind}_low.lorlib", cheap + "\n"), t.file(f"{kind}_high.lorlib", dear + "\n")
        t.ok("check", low, "--against", low)
        t.ok("check", high, "--against", high)
        t.ok("check", low, "--against", high)
        t.no("check", high, "--against", low)


@law("expressions")
def parentheses_and_fresh_names_preserve_arguments(t):
    """Changing an identifier or parenthesizing an argument preserves data and work
    in every call position, including the first token after a loan's comma."""
    helpers = """
        fn NAME(word x) returns word steps infer { return x + 1; }
        fn id(mut array a, word value) returns word steps infer { return value; }
        stream emitOne(mut array a, word x) steps infer { emit a x; }
        proc put(array a, word x) { push a x; }
    """
    for expr, local, result in [("NAME(7)", "", 8), ("NAME - 1", "word NAME = 7;", 6)]:
        baseline = None
        for name in ("other", "word"):
            for argument in (expr, "(" + expr + ")"):
                decls = helpers if not local else helpers[helpers.index("fn id"):]
                source = decls + """
                    pool {
                      LOCAL
                      array a; word r = 0;
                      push a ARG;
                      call id(a, ARG) into r;
                      push a r;
                      call put(a, ARG);
                      call emitOne(a, ARG) upto 1 {} else {}
                      drop a; drop r;
                      CLEAN
                    }
                """
                source = source.replace("LOCAL", local).replace("CLEAN", "drop NAME;" if local else "")
                path = t.file("args.v", source.replace("ARG", argument).replace("NAME", name))
                require(t.words(path) == [[result] * 4], f"wrong data for {name} in {argument}")
                measured = (t.estimate(path), t.funding(path, AMPLE[1]))
                if baseline is None:
                    baseline = measured
                require(measured == baseline, f"price changed for {name} in {argument}")


@law("replacement")
def one_binding_per_module(t):
    """Every import permutation agrees on replacement, including a diamond,
    a dependency on the old provider and a distinct conflicting definition."""
    old = t.file("old.lorlib", "export f; fn f(word x) returns word steps infer { return 1; }")
    t.file("mid.lorlib", 'use "old.lorlib"; export f;')
    t.file("wrap.lorlib", 'use "mid.lorlib"; export g; '
           'fn g(word x) returns word steps infer { return f(x); }')
    f = "fn f(word x) returns word steps infer { return 2; }"
    cycle = t.file("cycle.lorlib", 'use "wrap.lorlib"; export f, g; ' + f)
    plain = t.file("plain.lorlib", f)
    t.file("shared.lorlib", "proc shared(array a) { push a 9; }")
    diamond = t.file("diamond.lorlib", 'use "./shared.lorlib"; ' + old.read_text().replace("export f;", ""))
    conflict = t.file("conflict.lorlib", old.read_text().replace("export f;", "") +
                      " proc shared(array a) { push a 8; }")
    for replacement in (cycle, plain, diamond, conflict):
        t.ok("check", replacement, "--against", old)
    body = "pool { array a; push a g(0); call shared(a); drop a; }"
    from itertools import permutations
    for deps in permutations(("old", "wrap", "shared")):
        imports = "".join(f'use "{dep}.lorlib"; ' for dep in deps)
        client = t.file("client.lor", imports + with_header(body, *AMPLE, [[1, 9]]))
        t.ok("check", client)
        for new in (old, diamond):
            t.ok("relink", client, old, new)
        for new, reason in [(cycle, "cycle"), (plain, "observed drops=[[2,9]]"),
                            (conflict, "ambiguous import 'shared'")]:
            message = t.no("relink", client, old, new)
            require(reason in message, f"wrong diagnostic for order {deps}: {message}")


@law("replacement")
def redundant_promises_preserve_clients(t):
    """A weaker restatement of a known ceiling cannot break a repeated call."""
    base = "export same; proc same(array a) ensures a.length == a.length "
    original = t.file("identity.lorlib", base + "{}")
    client = t.file("repeat.lor", 'use "identity.lorlib"; '
                    'proc outside(array x) ensures x.length == x.length { repeat 16 { call same(x); } } '
                    'pool { array a; call outside(a); drop a; }')
    t.ok("check", client)
    for offsets in [(1, 3, 7, 20), (20, 7, 3, 1, 7)]:
        extra = "".join(f"ensures a.length <= a.length + {k} " for k in offsets)
        new = t.file("extra.lorlib", base + extra + "{}")
        t.ok("check", new, "--against", original)
        t.ok("check", original, "--against", new)
        t.ok("relink", client, original, new)


@law("replacement")
def relink_equals_substitution(t):
    """`relink CLIENT OLD NEW` gives the verdict of checking the client with NEW
    written in place of OLD: accepted when only the cost falls, rejected when
    the delivered data changes."""
    old = "export f;\nfn f(word x) returns word steps infer { let t = x; return t + 1; }\n"
    providers = {"cheaper": "export f;\nfn f(word x) returns word steps infer { return x + 1; }\n",
                 "different": "export f;\nfn f(word x) returns word steps infer { return x + 2; }\n"}
    body = "pool { array out; push out f(5); drop out; }"
    probe = t.file("old/probe.lor", 'use "f.lorlib";\n' + body)
    t.file("old/f.lorlib", old)
    need = t.funding(probe, AMPLE[1])
    client = 'use "f.lorlib";\n' + with_header(body, need.draw, need.peak, need.frames, [[6]])
    t.ok("check", t.file("old/client.lor", client))
    for name, source in providers.items():
        new = t.file(f"old/{name}.lorlib", source)
        t.file(f"{name}/f.lorlib", source)
        relinked, _ = t.call("relink", t.directory / "old/client.lor", t.directory / "old/f.lorlib", new)
        substituted, _ = t.call("check", t.file(f"{name}/client.lor", client))
        require(relinked == substituted, f"relink and substitution disagree on the {name} provider")
        require(relinked == (name == "cheaper"), f"the {name} provider got the wrong verdict")


# ---------------------------------------------------------------------------
# Source text

@law("source text")
def layout_does_not_matter(t):
    """Line endings, indentation and comments change no answer."""
    commented = MIXED.replace("pool {", "// a comment with pool { inside\npool { // and one after code")
    variants = {
        "lf": commented, "crlf": commented.replace("\n", "\r\n"), "cr": commented.replace("\n", "\r"),
        "tabs": commented.replace("  ", "\t"), "flat": " ".join(MIXED.split()),
    }
    answers = {name: t.ok("explore", t.file(f"{name}.lor", text), 0) for name, text in variants.items()}
    different = [name for name, answer in answers.items() if answer != answers["lf"]]
    require(not different, f"these layouts change the answer: {different}")


@law("source text")
def hostile_input_fails_cleanly(t):
    """Malformed, oversized and deeply nested input is rejected with exit code 1
    within five seconds."""
    deep = 15000
    cases = {
        "nul": b"pool { array a; \x00 drop a; }",
        "not_utf8": b"pool { array a; drop a; } // \xff\xfe",
        "parentheses": "fn f(word x) returns word steps infer { return " + "(" * deep + "x" + ")" * deep + "; }",
        "blocks": "pool { word w = 0; " + "if w { " * 5000 + "} " * 5000 + "drop w; }",
        "literal": "pool { array a; push a " + "9" * 60000 + "; drop a; }",
        "count": "pool { repeat 99999999999999999999999999999999 { } }",
        "unclosed": "pool { array a; push a 1;",
        "oversized": "// " + "x" * 70000 + "\npool { }",
        "missing_import": 'use "nowhere.lorlib";\npool { }',
        "self_import": 'use "self_import.lor";\npool { }',
        "noise": "".join(map(chr, range(33, 127))) * 40,
    }
    failures = []
    for name, text in cases.items():
        try:
            accepted, said = t.call("check", t.file(f"{name}.lor", text), timeout=5)
            if accepted:
                failures.append(f"{name}: accepted")
            elif VERBOSE:
                print(f"      {name}: {said.splitlines()[0][:150]}")
        except Failure as failure:
            failures.append(f"{name}: {str(failure)[:60]}")
    require(not failures, "; ".join(failures))


@law("procedure facts")
def observed_parameter(t):
    """A successful request carries its actual width through an opaque owner.
    Another word of the same type cannot justify the same promise."""
    source = (ROOT / "examples/batch/ticket.lorlib").read_text().replace(
        "array a, word n", "array a, word other, word n")
    t.ok("check", t.file("ticket.lorlib", source))
    for i, (old, new) in enumerate([
            ("a.left.room >= n", "a.left.room >= other"),
            ("a.left.room >= n", "a.left"),
            ("issue a n", "issue a other"),
            ("t.spare >= t.room", "t.spare >= 1")]):
        wrong = t.file(f"broken{i}.lorlib", source.replace(old, new))
        require("cannot prove ensures" in t.no("check", wrong),
                "mutation should fail the proof")


@law("procedure facts")
def conditional_amount_is_not_progress(t):
    """An amount promised on one exit says nothing about how often it is
    taken. Promising the tag itself excludes a provider that always refuses."""
    def provider(name, body, promise):
        return t.file(name + ".lorlib", f"""
            proc choose(array a) returns ((array | array) a)
                ensures a.left.spare >= a.spare {promise} {{
              {body}
            }}
        """)
    success = provider("success", "left a array;", "ensures a.left")
    refusal = provider("refusal", "right a array;", "")
    t.ok("check", refusal)
    t.ok("check", success, "--against", refusal)
    t.no("check", refusal, "--against", success)
    lie = provider("lie", "right a array;", "ensures a.left")
    missing = t.no("check", lie)
    require("cannot prove ensures a.left" in missing and
            "the analysis still allows another exit" in missing, "missing required exit")


@law("procedure facts")
def replacement_keeps_bounds(t):
    """Increasing a public literal lower bound is a refinement.
    Renaming or moving a measure on a pair changes the contract."""
    def request(n):
        return t.file(f"width{n}.lorlib", f"""
            proc get(array a) returns ((pending | array) a)
                ensures a.left.width >= {n} {{ issue a 3; }}
        """)
    weak, strong = request(2), request(3)
    t.ok("check", strong, "--against", weak)
    t.no("check", weak, "--against", strong)
    def pair(name, measures):
        source = f"export Pair; linear Pair = (pending, pending) {measures};"
        return t.file(name + ".lorlib", source)
    original = pair("original", "measure size = first.width")
    extra = pair("extra", "measure other = second.width measure size = first.width")
    t.ok("check", extra, "--against", original)
    for change in ("measure size = second.width", "measure other = first.width"):
        changed = pair("changed", change)
        t.ok("check", changed)
        t.no("check", changed, "--against", original)


@law("procedure facts")
def refusal_preserves_words_independently_of_amounts(t):
    """A same-length edit on the refusal arm passes every size promise.
    An equality on the initialized words rules it out for all allocations."""
    promise = "ensures a.right.contents == a.contents"
    code = """
        export append;
        fn change(mut array a) steps infer {
          for x in a { set x = x + 1; }
        }
        proc append(array a) returns ((array | array) a)
            budget steps s + 20*n + 20 cells 2*s + 4 frames 2 growth 1
            ensures a.left when a.spare >= 1
            ensures a.right.spare == a.spare
            ensures a.right.length == a.length
            PROMISE {
          issue a 1;
          match a {
            left { fill a 9; left a array; }
            right { EDIT right a array; }
          }
        }
    """

    def provider(name, strong, mutate):
        return t.file(name + ".lorlib", code.replace("PROMISE", promise if strong else "")
                      .replace("EDIT", "call change(a);" if mutate else ""))

    strong, weak = provider("good", True, False), provider("weak", False, False)
    corrupt = provider("corrupt", False, True)
    t.ok("check", strong, "--against", weak)
    t.ok("check", corrupt, "--against", weak)
    for impl in (weak, corrupt):
        require("does not preserve " + promise in t.no("check", impl, "--against", strong),
                "lost the sequence obligation at replacement")
    err = t.no("check", provider("lie", True, True))
    require("cannot prove " + promise in err and "no equality of initialized words" in err,
            "a same-size mutation proved preservation")
    for impl, expected in ((strong, [0, 4294967295]), (corrupt, [1, 0])):
        client = t.file("caller.lor", f'use "{impl.name}";' + """
            pool { array a; push a 0; push a 4294967295; call append(a);
              match a { left {} right {} } drop a; }
        """)
        require(t.drops(client, cells=4) == [Drop(2, 2, expected)], "wrong refused data")
        require(t.words(client) == [[0, 4294967295, 9]], "wrong committed data")


@law("procedure facts")
def sequence_equality_follows_the_owner(t):
    """Rebase equalities across renamed arguments, reordered pairs and calls.
    Losing the public promise must lose the proof even with unchanged code."""
    source = """
        proc flip(array x, array y) returns ((array, array) pair)
            ensures pair.first.contents == y.contents
            ensures pair.second.contents == x.contents {
          pack y x as pair;
        }
    """
    provider = t.file("flip.lorlib", source)
    client = t.file("roundtrip.lorlib", """
        use "flip.lorlib";
        proc roundtrip(array a, array b)
            ensures a.contents == a.contents
            ensures b.contents == b.contents
            ensures a.length == a.length
            ensures b.length == b.length {
          call flip(a, b);
          unpack pair as b a;
          call flip(b, a);
          unpack pair as a b;
        }
    """)
    t.ok("check", client)
    wrong = t.file("wrong.lorlib", source.replace("== y.contents", "== x.contents"))
    require("different input" in t.no("check", wrong), "origin ignored the input path")
    provider.write_text(source.replace("contents", "length"))
    t.ok("check", provider)
    require("cannot prove ensures a.contents" in t.no("check", client),
            "caller recovered private sequence equality")
    client.write_text("\n".join(line for line in client.read_text().splitlines()
                                if "contents" not in line))
    t.ok("check", client)
    # No identity survives a new allocation, a write, or a trim.
    for body in ["drop a; array a;", "push a 0;", "trim a;",
                 "issue a 2; match a { left { fill a 0; } right {} }"]:
        bad = t.file("edit.lorlib", "proc edit(array a) ensures a.contents == a.contents { "
                     + body + " }")
        require("cannot prove ensures" in t.no("check", bad), f"forgot write in {body}")


@law("procedure facts")
def sequence_suffix_substitutes_in_order(t):
    """By-value arguments can be renamed, permuted and repeated. Dropping
    the public suffix still permits a length promise when supplied separately."""
    clause = "ensures a.contents == a.contents ++ [n]"
    original = f"proc add(array a, word n) {clause} {{ push a n; }}"
    add = t.file("add.lorlib", original)
    code = """
        use "add.lorlib";
        proc example(array a, word x, word y)
            ensures a.length == a.length + 4
            ensures a.contents == a.contents ++ [y,x,x,4294967295] {
          call add(a,y); call add(a,x); call add(a,x); call add(a,0xFFFFFFFF);
        }
    """
    wrapper = t.file("example.lorlib", code)
    t.ok("check", wrapper)
    for change in ["x,y,x", "y,y,x", "y,x,0"]:
        bad = t.file("bad.lorlib", code.replace("y,x,x", change))
        require("appended words differ" in t.no("check", bad), "accepted reordered suffix")
    for invalid in ["a", "a.length", "4294967296", "n+1", "n,", ",n", "n][1", "x"]:
        bad = t.file("bad.lorlib", original.replace("[n]", f"[{invalid}]"))
        require("cannot prove ensures" not in t.no("check", bad), f"parsed suffix [{invalid}]")
    add.write_text(original.replace(clause, "ensures a.length == a.length + 1"))
    require("cannot prove ensures a.contents" in t.no("check", wrapper), "used private body")
    wrapper.write_text(code.replace("ensures a.contents == a.contents ++ [y,x,x,4294967295]", ""))
    t.ok("check", wrapper)


@law("procedure facts")
def sequence_suffix_survives_rollback(t):
    """A trim undoes a known append. A pop returns its final word.
    Neither operation can read a word beyond the tracked suffix."""
    code = """
        proc transfer(array a, array b, word x, word y)
            ensures a.contents == a.contents
            ensures b.contents == b.contents ++ [y,x] {
          push a x; push a y; push a 9; trim a;
          if pop last = a { push b last; }
          if pop last = a { push b last; }
        }
    """
    lib = t.file("transfer.lorlib", code)
    t.ok("check", lib)
    for wrong in [code.replace("[y,x]", "[x,y]"), code.replace("push a y;", ""),
                  code.replace("trim a;", ""), code.replace("push a x;", "trim a; push a x;")]:
        require("cannot prove ensures" in t.no("check", t.file("wrong.lorlib", wrong)),
                "inferred an unknown input word")
    path = t.file("client.lor", """
        use "transfer.lorlib";
        pool {
          array a; array b; push a 1; push b 2;
          call transfer(a, b, 0, 4294967295); drop a; drop b;
        }
    """)
    require(t.words(path) == [[1], [2, 4294967295, 0]], "bad round trip")


@law("release histories")
def an_exact_list_implies_every_whole_suffix(t):
    """A suffix ignores earlier arrays, never earlier words of a result."""
    path = t.file("terminal.lor", """
        pool {
          array a; push a 1; push a 2;
          array b; push b 4; push b 5; trim b;
          array c; drop c; drop b; drop a;
        }
    """)
    whole = ["-", "4", "1,2"]
    for action in [["portable", path], ["verify", path, *AMPLE],
                   ["require", path, AMPLE[0], AMPLE[2]]]:
        t.ok(*action, "--drops", *whole)
        for i in range(len(whole)):
            t.ok(*action, "--suffix", *whole[i:])
        t.no(*action, "--drops", *whole[1:])
        for wrong in [[], ["2"], ["1"], ["4"], ["4", "2"], ["4", "-"], list(reversed(whole))]:
            t.no(*action, "--suffix", *wrong)
    for flags in [["--suffix", "1,2", "--drops"], ["--drops", "--suffix", "1,2"],
                  ["--suffix", "1,2", "--suffix", "1,2"], ["--suffix", str(MASK + 1)]]:
        t.no("portable", path, *flags)


@law("release histories")
def public_data_survives_private_releases(t):
    """Only releases after the last opaque call can establish a suffix."""
    proc = """proc visit(array x) budget steps s + 4 cells 2*s + 2 frames 1 growth 0
        ensures x.contents == x.contents { BODY }"""
    providers = [t.file(f"v{n}.lorlib", proc.replace("BODY", body))
                 for n, body in enumerate(["", "array y; drop y;"])]
    for old, new in [providers, providers[::-1]]:
        t.ok("check", new, "--against", old)
    for n, impl in enumerate(providers):
        source = f"""
            use "{impl.name}";
            pool {{
              array x; push x 9; array marks; push marks 3; drop marks;
              call visit(x); drop x;
            }}
        """
        path = t.file("client.lor", source)
        t.ok("portable", path, "--suffix", "9")
        expected = ["3", *(["-"] if n else []), "9"]
        t.ok("verify", path, *AMPLE, "--drops", *expected)
        for what in [["--drops", *expected], ["--suffix", *expected], ["--suffix", "3", "9"]]:
            require("known suffix=[[9]]" in t.no("portable", path, *what),
                    "used an unpublished private trace")
        late = source.replace("drop marks;", "").replace("drop x;", "drop marks; drop x;")
        path.write_text(late)
        t.ok("portable", path, "--suffix", "3", "9")
        path.write_text(late.replace("drop x;", "call visit(x); drop x;"))
        t.no("portable", path, "--suffix", "3", "9")
        t.ok("portable", path, "--suffix", "9")


@law("release histories")
def a_refusal_can_change_the_guaranteed_suffix(t):
    """Vary the first release through a resize and leave a common final one."""
    source = """
        pool {
          array a;
          reserve a 1 { fill a 7; } else {}
          drop a;
          array b; push b 11; drop b;
        }
    """
    path = t.file("resize.lor", source)
    t.ok("portable", path, "--suffix", "11")
    t.ok("portable", path, "--suffix", "7", "11")
    t.no("portable", path, "--suffix", "-", "11")
    t.ok("verify", path, *AMPLE, "--suffix", "7", "11")
    t.no("verify", path, *AMPLE, "--suffix", "-", "11")
    t.no("require", path, AMPLE[0], 0, "--suffix", "-", "11")
    earlier = source.replace("array a;", "array b; push b 11; array a;")
    earlier = earlier.replace("array b; push b 11; drop b;", "drop b;")
    path.write_text(earlier)
    t.ok("portable", path, "--suffix", "11")


@law("release histories")
def bounded_history_never_invents_a_start(t):
    """A truncated history retains a suffix and loses completeness."""
    for n in [0, 1, 7, 63, 64, 65, 128, 1024]:
        path = t.file("batch.lor", f"pool {{ repeat {n} {{ array a; push a 3; drop a; }} }}")
        xs = ["3"] * n
        if n <= 64:
            t.ok("portable", path, "--drops", *xs)
        else:
            t.no("portable", path, "--drops", *xs[-64:])
            t.no("portable", path, "--suffix", *xs[-65:])
        if n:
            t.ok("portable", path, "--suffix", *xs[-64:])
        t.ok("verify", path, *AMPLE, "--drops", *xs)
        t.no("portable", path, "--suffix", "8")


@law("release histories")
def repeated_blocks_have_an_independent_copy_count(t):
    """A periodic prefix can stop at a whole block or partway through one."""
    path = t.file("samples.lor", "")
    for n in [0, 1, 32, 33, 200, 2048]:
        body = f"array a; repeat {n} {{ push a 7; push a 9; }}"
        extra = "push a 7; push a 3;" if n < 2048 else ""
        path.write_text("pool { " + body + extra + " drop a; }")
        words = ["7", "9"] * n + (["7", "3"] if extra else [])
        csv = ",".join(words)
        t.ok("portable", path, "--drops", csv)
        t.ok("verify", path, 100000, 20000, 0, "--drops", csv)
        for i in [0, len(words)//2, len(words)-1]:
            wrong = words.copy()
            wrong[i] = "4"
            t.no("portable", path, "--suffix", ",".join(wrong))
        t.no("portable", path, "--suffix", ",".join(words[:-1]))
    path.write_text("pool { array a; repeat 4096 { push a 7; } drop a; }")
    t.ok("portable", path, "--suffix", ",".join(["7"] * 4096))
    path.write_text(path.read_text().replace("drop a;", "push a 7; drop a;"))
    t.no("portable", path, "--suffix", ",".join(["7"] * 4096))
    require("4096 words" in t.no("portable", path, "--suffix", ",".join(["7"] * 4097)),
            "ignored the limit on observation size")


@law("release histories")
def pop_can_recover_the_last_word_of_a_nonempty_period(t):
    """At length zero no copy exists. A prior positive length permits one pop."""
    for n in [0, 1, 33, 100, 360]:
        path = t.file("shrink.lor", f"""
            pool {{
              array a; array b;
              repeat {n} {{ push a 0; }}
              repeat {n} {{ trim a; }}
              if pop x = a {{ push b x; }}
              repeat {n} {{ push a 5; push a 13; }}
              if pop x = a {{ push b x; }}
              push a 3; drop a; drop b;
            }}
        """)
        values = ([5, 13] * n)[:-1] + [3]
        outputs = [",".join(map(str, values)), "13" if n else "-"]
        t.ok("portable", path, "--drops", *outputs)
        t.ok("verify", path, *AMPLE, "--drops", *outputs)
        t.no("portable", path, "--suffix", "0")


@law("release histories")
def a_successful_first_write_does_not_prove_a_period(t):
    """Later values can differ. A fully funded reservation cannot fail for storage."""
    path = t.file("change.lor", "")
    for step, result in [
        ("push a len(a);", list(range(100))),
        ("if len(a) < 81 { push a 7; } else { push a 9; }", [7]*81 + [9]*19),
        ("reserve a 1 { fill a 7; } else {}", [7]*100),
    ]:
        path.write_text("pool { array a; repeat 100 { " + step + " } drop a; }")
        t.ok("verify", path, *AMPLE, "--drops", ",".join(map(str, result)))
        uniform = ",".join([str(result[0])] * len(result))
        if step.startswith("reserve"):
            t.ok("portable", path, "--suffix", uniform)
            t.no("portable", path, "--suffix", uniform + ",7")
            t.no("verify", path, 10000, 2, 0, "--suffix", uniform)
        else:
            require("cannot prove suffix=" in t.no("portable", path, "--suffix", uniform),
                    "missing change of value")


@law("procedure facts")
def excluded_exit_keeps_other_alternatives(t):
    """With room for one message, exclude neither being sent. Either one
    or both can succeed. Weaker guards transfer only under their conditions."""
    base = ROOT / "examples/quotas"
    t.file("worker.lorlib", (base / "worker.lorlib").read_text())
    src = (base / "pair.lorlib").read_text()
    clause = "ensures !job.right.right when job.credit >= 1 && job.room >= 1"
    strong = t.file("pair.lorlib", src)
    require(clause in t.ok("interface", strong), "missing negative tag")
    for guard in ["job.credit >= 1", "job.room >= 1"]:
        bad = src.replace(clause, f"ensures !job.right.right when {guard}")
        require("cannot prove ensures !job.right.right" in t.no("check", t.file("bad.lorlib", bad)),
                "excluded a possible path")
    weak = t.file("weak.lorlib", src.replace(clause, clause.replace("room >= 1", "room >= 2")))
    t.ok("check", strong, "--against", weak)
    require(f"does not preserve {clause}" in t.no("check", weak, "--against", strong),
            "weakened an exclusion")
    one = (base / "pair.lor").read_text().replace("repeat 2", "repeat 1")
    path = t.file("pair.lor", one)
    require("Calls=1..2" in t.ok("portable", path, "--spends", "Calls=1..2"), "lost one slot")
    t.no("portable", path, "--spends", "Calls=2")
    path.write_text(one.replace("pair.lorlib", "weak.lorlib"))
    require("Calls=0..2" in t.ok("portable", path), "lost the guard on an exclusion")
    t.no("portable", path, "--spends", "Calls=1..2")
    # A binary negative promise lets an importing wrapper prove the other tag.
    offer = t.file("offer.lorlib", """
        proc offer(array a) returns ((pending | array) a)
            ensures !a.right when a.spare >= 1 { issue a 1; }
    """)
    t.ok("check", t.file("accept.lorlib", """
        use "offer.lorlib";
        proc request(array a) returns ((pending | array) a)
            ensures a.left when a.spare >= 1 { call offer(a); }
    """))
    offer.write_text("proc f(array a) ensures !a.length == 0 {}")
    require("only an exit tag" in t.no("check", offer), "negated a measure")


@law("procedure facts")
def sequence_aliases_are_typed_and_private(t):
    """The public name, observation kind and resolved field all matter."""
    base = "linear O = (array, array) sequence original = first.contents;"
    old = t.file("old.lorlib", base)
    for other in ["sequence original = second.contents", "measure original = first.length",
                  "sequence renamed = first.contents"]:
        new = t.file("new.lorlib", "linear O = (array, array) " + other + ";")
        t.ok("check", new)
        t.no("check", new, "--against", old)
    visible = t.ok("interface", old)
    require("sequence original" in visible and "first" not in visible, "private path disclosed")
    for decl in ["measure x = contents", "sequence x = length",
                 "sequence x = contents measure x = spare"]:
        t.no("check", t.file("bad.lorlib", "linear T = array " + decl + ";"))
    for clause in ["a.contents == 0", "a.contents == a.spare", "a.length == a.contents",
                   "a.contents <= a.contents", "a.contents == a.contents + 1",
                   "o.first.contents == a.contents", "o.contents == a.contents",
                   "o.original == o.first.contents", "o.original == o.original - 1",
                   "a.left when o.original >= 1"]:
        result = "returns ((array | array) a, O o)" if "when" in clause else ""
        body = "left a array;" if result else ""
        bad = t.file("use.lorlib", f'use "old.lorlib"; proc read(array a, O o) {result} '
                     f'ensures {clause} {{ {body} }}')
        require("cannot prove ensures" not in t.no("check", bad), f"untyped clause {clause}")


@law("procedure facts")
def recovery_uses_only_public_measures(t):
    """Canceling a complete batch leaves enough room to reserve its offsets
    again. Erasing any promise along the way breaks that derivation even
    though the executable bodies are identical."""
    base = ROOT / "examples/batch"
    sources = {p.name: p.read_text() for p in base.glob("*.lorlib")}
    for name, source in sources.items():
        t.file(name, source)
    client = t.directory / "recover.lorlib"
    for provider in ("records-first", "offsets-first"):
        t.ok("check", t.file(client.name, sources[client.name].replace("offsets-first", provider)))
    wrong = t.file("wrong.lorlib", sources[client.name].replace("issue index 2", "issue index 3"))
    require("cannot prove ensures index.left" in t.no("check", wrong), "unfunded retry")
    for name, assertion in [
            ("ticket.lorlib", "ensures t.spare >= t.room"),
            ("ticket.lorlib", "ensures t.contents == t.prefix"),
            ("batch.lorlib", "ensures data.contents == job.entries"),
            ("offsets-first.lorlib", "ensures job.right.second.contents == index.contents"),
            ("batch.lorlib", "ensures offsets.spare >= job.offsets"),
            ("offsets-first.lorlib", "ensures job.left.offsets >= 2")]:
        weakened = t.file(name, sources[name].replace(assertion, ""))
        t.ok("check", weakened)
        require("cannot prove ensures" in t.no("check", client),
                f"client should need {assertion}")
        t.file(name, sources[name])
    batch = sources["batch.lorlib"]
    for wrong in ("job.records", "job.second.room"):
        t.no("check", t.file("batch.lorlib", batch.replace(
            "offsets.spare >= job.offsets", "offsets.spare >= " + wrong)))


@law("procedure facts")
def reservation_order_is_observable(t):
    """Two mutually conforming providers can leave different space for a
    retry. Dropping the competing array first removes that distinction."""
    base = ROOT / "examples/batch"
    for source in base.glob("*.lorlib"):
        t.file(source.name, source.read_text())
    old, new = [t.directory / (order + "-first.lorlib") for order in ("offsets", "records")]
    t.ok("check", old, "--against", new)
    t.ok("check", new, "--against", old)
    goal = [[], [42, 42]]
    for kind, bounds in (("retry", [4, 7]), ("early", [3, 3])):
        source = (base / (kind + ".lor")).read_text()
        clients = []
        for provider in (old, new):
            body = re.sub(r'use ".*?";', f'use "{provider.name}";', source)
            body = re.sub(r'pool .*?\{', 'pool {', body)
            clients.append(t.file(kind + provider.stem + ".lor", body))
        steps, frames = AMPLE[0], AMPLE[2]
        require([t.least(p, steps, frames, goal) for p in clients] == bounds,
                f"wrong delivery thresholds for {kind}")
        claim = with_header(clients[0].read_text(), steps, bounds[0], frames, goal)
        client = t.file("claim.lor", claim)
        t.ok("check", client)
        if kind == "early":
            t.ok("relink", client, old, new)
        else:
            require("at 5 cells" in t.no("relink", client, old, new), "wrong first witness")


@law("portable admission")
def portable_price_follows_the_interface(t):
    """An intermediate procedure sees the full published budget. Changing
    only the implementation keeps the portable quote and admits both runs."""
    def provider(body):
        return f"""
            export add;
            proc add(array a) budget steps s + 97 cells 2*s + 20 frames 3 growth 2 {{
                {body}
            }}
        """
    one = provider("push a 7;")
    two = provider("push a 8; push a 9;")
    ref = t.file("other.lorlib", one)
    mid = t.file("mid.lorlib", """
        use "add.lorlib";
        export wrapped;
        proc wrapped(array a) { call add(a); }
    """)
    client = t.file("client.lor", """
        use "mid.lorlib";
        pool { array a; call wrapped(a); drop a; }
    """)
    estimates = []
    for source, words in ((one, [7]), (two, [8, 9])):
        impl = t.file("add.lorlib", source)
        t.ok("check", impl, "--against", ref)
        t.ok("check", ref, "--against", impl)
        found = re.search(r"steps<=(\d+) cells<=(\d+) frames<=(\d+)", t.ok("portable", client))
        require(found, "no portable quote")
        limits = tuple(map(int, found.groups()))
        require(all(x >= y for x, y in zip(limits, (97, 20, 4))), "private discount escaped")
        estimates.append((limits, t.listing(mid)))
        t.ok("portable", client, *limits)
        require([d.words for d in t.drops(client, *limits)] == [words], "wrong linked provider")
        for i in range(3):
            small = list(limits)
            small[i] -= 1
            t.no("portable", client, *small)
    require(estimates[0] == estimates[1], "private body changed a public estimate")
    bad = t.file("under.lorlib", mid.read_text().replace("proc wrapped(array a)",
        "proc wrapped(array a) budget steps s + 96 cells 2*s + 20 frames 4 growth 2"))
    require("cannot prove budget" in t.no("check", bad), "underpriced wrapper")


@law("procedure facts")
def progress_uses_the_promised_threshold(t):
    """A guard only permits refusal below the threshold. A replacement may
    promise progress with less room. The caller needs the promise to apply
    to the right input and the threshold it actually has."""
    def request(filename, n, body="issue a 2;"):
        return t.file(filename + ".lorlib", f"""
            proc take(array a) returns ((pending | array) a)
                ensures a.left when a.spare >= {n} {{ {body} }}
        """)
    strong = request("two", 2)
    weak = request("three", 3)
    t.ok("check", strong, "--against", weak)
    t.no("check", weak, "--against", strong)
    for bad in (request("tooLittle", 1), request("refuse", 2, "right a pending;")):
        require("cannot prove ensures a.left when" in t.no("check", bad), "unearned exit")
    for name, threshold, valid in (("two", 2, True), ("three", 2, False), ("two", 3, True)):
        body = f"""
            use "{name}.lorlib";
            proc wrap(array b, array a) returns (array b, (pending | array) a)
                ensures a.left when a.spare >= {threshold} {{ call take(a); }}
        """
        caller = t.file("wrap.lorlib", body)
        if valid:
            t.ok("check", caller)
        else:
            require("cannot prove ensures" in t.no("check", caller), "guard was too weak")
        wrong = t.file("wrong.lorlib", body.replace("when a.spare", "when b.spare"))
        require("cannot prove ensures" in t.no("check", wrong), "guard followed the wrong input")


# ---------------------------------------------------------------------------
# Resumable owners

def next_prices(t, path, owner, size):
    answer = t.ok("next", path, owner, size)
    entries = re.findall(r"steps<=(\d+) cells<=(\d+) frames<=(\d+)", answer)
    require(len(entries) == 2, "expected both resume and cancel prices")
    return [tuple(map(int, entry)) for entry in entries]


@law("resumption")
def fit_uses_the_current_handle(t):
    """The non-consuming fit test agrees with the public next-call price on
    all three axes. A different live array cannot alter the quote."""
    lib = t.file("drain.lorlib", (ROOT / "examples/lib/drain.lorlib").read_text())
    for size in (0, 1, 3, 8):
        prices = next_prices(t, lib, "Drain", size)
        for (op, name), price in zip([("resume", "takeLast"), ("cancel", "stop")], prices):
            raw = t.ok("price", lib, name, size).splitlines()[0]
            require("steps<=%d cells<=%d frames<=%d" % price in raw,
                    "next must use the method's public bill")
            for axis in (None, 0, 1, 2):
                budget = list(price)
                if axis is not None:
                    if not budget[axis]:
                        continue
                    budget[axis] -= 1
                limit = "steps %d cells %d frames %d" % tuple(budget)
                source = f"""
                    use "drain.lorlib";
                    pool {{
                      array a;
                      repeat {size} {{ push a 9; }}
                      call start(a);
                      array flag; push flag 7;
                      if fits {op} a {limit} {{ push flag 1; }} else {{ push flag 0; }}
                      cancel(a);
                      drop flag; drop a;
                    }}
                """
                got = t.words(t.file("probe.lor", source))
                require(got == [[7, int(axis is None)], [9] * size], f"{op} {size} {limit}: {got}")


@law("resumption")
def yielded_state_reprices_the_next_call(t):
    """Popping one item yields a smaller owner. Reusing the initial price
    would make the caller miss its second turn."""
    lib = t.file("lib/drain.lorlib", (ROOT / "examples/lib/drain.lorlib").read_text())
    initial, _ = next_prices(t, lib, "Drain", 3)
    after, _ = next_prices(t, lib, "Drain", 2)
    require(any(a > b for a, b in zip(initial, after)), "yield must shrink the quoted size")
    source = (ROOT / "examples/drain.lor").read_text()
    source = re.sub(r'pool .*?\{', 'pool {', source)
    for price, expected in ((after, [[30, 20], [10]]), ((0, 0, 0), [[30], [10, 20]])):
        client = re.sub(r"steps \d+ cells \d+ frames \d+",
                        "steps %d cells %d frames %d" % price, source)
        require(t.words(t.file("client.lor", client)) == expected, "wrong continuation")
    for wrong in ("cancel(job); cancel(job);", "cancel(job); resume(job);", "open job;"):
        t.no("check", t.file("wrong.lor", source.replace("cancel(job);", wrong, 1)))


@law("resumption")
def resumption_is_public(t):
    """Importing a handle preserves its operations. Replacement cannot
    detach or redirect a method while leaving all procedure prices intact."""
    source = (ROOT / "examples/lib/drain.lorlib").read_text()
    old = t.file("drain.lorlib", source)
    bridge = t.file("bridge.lorlib", 'use "drain.lorlib"; export Drain, takeLast, stop;')
    require(next_prices(t, old, "Drain", 5) == next_prices(t, bridge, "Drain", 5),
            "re-export lost the contract")
    detached = source.replace(" resume takeLast cancel stop", "")
    redirected = source.replace("cancel stop", "cancel close").replace(
        "takeLast, stop;", "takeLast, stop, close;")
    redirected += "\nproc close(Drain job) returns (array job) { open job; }"
    for variant in (detached, redirected):
        path = t.file("new.lorlib", variant)
        t.ok("check", path)
        require("resumption contract" in t.no("check", path, "--against", old),
                "method identity should be checked")
    t.no("check", t.file("missing.lorlib", 'use "drain.lorlib"; export Drain, takeLast;'))
    for mutation in ("resume absent cancel stop", "resume stop cancel stop",
                     "resume takeLast", "resume start cancel stop"):
        t.no("check", t.file("invalid.lorlib", source.replace("resume takeLast cancel stop", mutation)))
    for cancel in ("proc stop(Drain job, word w) returns (array job) { open job; }",
                   "proc stop(Drain job) returns ((Drain | array) job) { left job array; }"):
        t.no("check", t.file("invalid.lorlib", source.split("proc stop")[0] + cancel))


@law("resumption")
def successor_can_change_protocol(t):
    """The next owner decides the method, arity and price. The caller
    can switch from opening a session to sending words without unpacking it."""
    lib = t.file("stage.lorlib", """
        linear First = array resume begin cancel stopFirst;
        linear More = array resume append cancel stopMore;
        proc begin(First job) returns (More job) {
            open job; seal job as More;
        }
        proc stopFirst(First job) returns (array job) { open job; }
        proc append(More job, word w) {
            open job; push job w; seal job as More;
        }
        proc stopMore(More job) returns (array job) { open job; }
        proc make(array job) returns (First job) { seal job as First; }
    """)
    first, _ = next_prices(t, lib, "First", 0)
    more, _ = next_prices(t, lib, "More", 0)
    require(first != more, "expected distinct allowances")
    source = """
        use "stage.lorlib";
        pool {
          array job; call make(job);
          resume(job);
          resume(job, 42);
          cancel(job); drop job;
        }
    """
    require(t.words(t.file("stage.lor", source)) == [[42]], "method did not follow the new type")
    t.no("check", t.file("early.lor", source.replace("resume(job);", "")))
    t.no("check", t.file("late.lor", source.replace("resume(job, 42);", "resume(job);")))


@law("resumption")
def cheaper_turn_can_change_delivery(t):
    """A cheaper advertised resume can enable a different branch on
    rebuild. Conformance still holds and relinking detects the data change."""
    body = (ROOT / "examples/lib/drain.lorlib").read_text()
    marker = "returns (((saved, Drain) | array) job)"
    liberal = body.replace(marker, marker +
        " budget steps s + 100 + n*n cells 2*s + 12 frames 2 growth 0")
    old, new = t.file("old.lorlib", liberal), t.file("new.lorlib", body)
    t.ok("check", new, "--against", old)
    t.no("check", old, "--against", new)
    offer, _ = next_prices(t, new, "Drain", 2)
    larger, _ = next_prices(t, old, "Drain", 2)
    require(larger[0] > offer[0], "no change to resume price")
    client = (ROOT / "examples/drain.lor").read_text().replace("lib/drain.lorlib", "old.lorlib")
    client = re.sub(r'pool .*?\{', 'pool {', client)
    client = re.sub(r"steps \d+ cells \d+ frames \d+",
                    "steps %d cells %d frames %d" % offer, client)
    path = t.file("observe.lor", with_header(client, *AMPLE, [[30], [10, 20]]))
    t.ok("check", path)
    t.ok("portable", path)
    message = t.no("relink", path, old, new)
    require("observed drops=[[30,20],[10]]" in message, "expected a second yield")
    for price, expected in ((larger, [[30, 20], [10]]),
                            ((larger[0] - 1, *larger[1:]), [[30], [10, 20]])):
        tested = re.sub(r"steps \d+ cells \d+ frames \d+",
                        "steps %d cells %d frames %d" % price, client)
        require(t.words(t.file("reprice.lor", tested)) == expected, "wrong polynomial cutoff")


# ---------------------------------------------------------------------------

def catalogue():
    for entry in LAWS:
        print(f"{entry.name} ({entry.aspect})")
        print("    " + " ".join(entry.run.__doc__.split()))


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("cli", nargs="?", default=ROOT / ".lake/build/bin/lorenz")
    parser.add_argument("--list", action="store_true")
    parser.add_argument("-k", default="")
    parser.add_argument("-v", action="store_true")
    options = parser.parse_args()
    global VERBOSE
    VERBOSE = options.v
    if options.list:
        catalogue()
        return 0
    cli = Path(options.cli).resolve()
    counts = {"PASS": 0, "FAIL": 0}
    with tempfile.TemporaryDirectory() as scratch:
        for entry in LAWS:
            if options.k not in entry.name and options.k not in entry.aspect:
                continue
            directory = Path(scratch) / entry.name
            directory.mkdir()
            try:
                entry.run(Bench(cli, directory))
                outcome, detail = "PASS", ""
            except Failure as failure:
                outcome, detail = "FAIL", str(failure)
            counts[outcome] += 1
            print(f"{outcome:5} {entry.name}" + (f": {detail}" if detail else ""))
    print(", ".join(f"{count} {outcome.lower()}" for outcome, count in counts.items() if count))
    return 1 if counts["FAIL"] else 0


if __name__ == "__main__":
    sys.exit(main())
