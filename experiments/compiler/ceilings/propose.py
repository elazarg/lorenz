"""Suggest cut invariants and instruction balances for an integer Wasm export.

All results are hints. The checker must separately establish every proposed
invariant, ingress cost and path transfer on the actual code.
"""
import argparse
from collections import defaultdict
from dataclasses import dataclass, field, replace
from functools import lru_cache
import json
from pathlib import Path
import subprocess
import sys

import z3 as z

# Reuse the experimental reader. Lean reads the same bytes independently.
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "review/ceilings/bitvector"))
from binary import decode, need, Refused

WORD = 1 << 32
START = -1
END = -2
TIMEOUT_MS = 3000


def compact(code):
    """Resolve binary instruction targets into the checker's PC space."""
    pc = [0]
    for op in code:
        need(op.tag not in (4, 5), "unsupported if or else")
        pc.append(pc[-1] + (op.tag != 11))

    def addr(i):
        return pc[i] if i >= 0 else i

    return [replace(op, target=addr(op.target), stop=addr(op.stop))
            for op in code if op.tag != 11]


def live_in(edges, xs):
    """Track values that affect a branch, including in later regions."""
    deps = {x.get_id(): {i} for i, x in enumerate(xs)}

    def uses(term):
        key = term.get_id()
        if key not in deps:
            deps[key] = set().union(*(uses(y) for y in term.children()))
        return deps[key]

    live = defaultdict(set)
    for p in edges:
        for test in p.tests:
            live[p.src].update(uses(test))
    changed = True
    while changed:
        changed = False
        for p in reversed(edges):
            here = live[p.src]
            n = len(here)
            for i in tuple(live[p.dst]):
                here.update(uses(p.out[i]))
            if len(here) > n:
                changed = True
    return live


def expr(e, xs):
    if isinstance(e, str):
        return xs[int(e[1:])]
    if isinstance(e, int):
        return e
    op, left, right = e
    a, b = expr(left, xs), expr(right, xs)
    if op == "add":
        return a + b
    if op == "mul":
        return a * b
    if op == "mod":
        return a % b
    if op == "eq":
        return a == b
    if op == "lt":
        return a < b
    if op == "le":
        return a <= b
    raise Refused(f"unknown expression {op}")


def val(n):
    return z.IntVal(n) if isinstance(n, int) else n


def word(x):
    return z.simplify(val(x) % WORD)


def arithmetic(op, a, b, fresh):
    """Overapproximate Word operations with linear constraints.

    For unhandled expressions drop their value, keeping the stack effect.
    Division and remainder by constants and contiguous masks stay exact.
    """
    if op in (70, 71, 73, 75, 77, 79):
        p = {70: a == b, 71: a != b, 73: a < b,
             75: a > b, 77: a <= b, 79: a >= b}[op]
        return z.If(p, 1, 0)
    if op == 106:
        return word(a + b)
    if op == 107:
        return word(a - b)
    if op in (108, 113) and z.is_int_value(a):
        a, b = b, a
    if z.is_int_value(b):
        k = b.as_long()
        if op == 108:
            return word(a * k)
        if op == 110 and k:
            return a / k
        if op == 112 and k:
            return a % k
        if op == 113:
            if k & (k+1) == 0:
                return a % (k+1)
            # Extract an aligned field, including the rounded endpoint
            # of a loop unrolled by a power of two.
            unit = k & -k
            field = k // unit
            if field & (field+1) == 0:
                return ((a / unit) % (field+1)) * unit
        if op == 116:
            return word(a * (1 << (k % 32)))
        if op == 118:
            return a / (1 << (k % 32))
    return fresh()


@dataclass(eq=False)
class Edge:
    src: int
    dst: int
    cost: int
    out: tuple
    guard: object
    tests: tuple
    outcomes: dict = field(default_factory=dict)
    paid: object = None
    active: object = None


def paths(entry, limit, code, heads, xs, src):
    """Explore from one cut to the next, charging the opener on entry."""
    guard = [z.And(0 <= x, x < WORD) for x in xs]
    first = src
    start = xs
    if src == START:
        first = 0
        guard.append(xs[0] <= limit)
        n = len(entry.params)
        start = xs[:n] + (z.IntVal(0),) * (len(xs) - n)
    work = [(first, start, (), tuple(guard), (), 0)]
    visits = 0
    while work:
        pc, regs, stack, pre, tests, cost = work.pop()
        stack, regs, pre = list(stack), list(regs), list(pre)

        def fresh():
            v = z.FreshInt()
            pre.append(z.And(0 <= v, v < WORD))
            return v

        while True:
            visits += 1
            need(visits <= 50000, "path search budget")
            if pc == len(code):
                yield Edge(src, END, cost, (), z.And(*pre, *tests), tests)
                break
            if cost and pc in heads:
                need(not stack, "nonempty cut stack")
                yield Edge(src, pc, cost, tuple(regs), z.And(*pre, *tests), tests)
                break
            op = code[pc]
            tag, arg = op.tag, op.arg
            pc += 1
            cost += 1
            pop, push = stack.pop, stack.append
            if tag in (0, 15):
                yield Edge(src, END, cost, (), z.And(*pre, *tests), tests)
                break
            if tag in (1, 2, 3):
                continue
            if tag == 12:
                need(not stack, "branch unwinding")
                pc = op.target
            elif tag == 13:
                test = pop()
                need(not stack, "conditional branch unwinding")
                work.append((op.target, tuple(regs), (), tuple(pre), (*tests, test != 0), cost))
                tests = (*tests, test == 0)
            elif tag == 16:
                args, results = entry.imports[arg]
                for _ in args:
                    pop()
                for _ in results:
                    push(fresh())
            elif tag in (26, 36):
                pop()
            elif tag == 27:
                cond, b, a = pop(), pop(), pop()
                push(z.If(cond == 0, b, a))
            elif tag == 32:
                push(regs[arg])
            elif tag in (33, 34):
                regs[arg] = stack[-1] if tag == 34 else pop()
            elif tag == 35:
                push(fresh())
            elif 40 <= tag <= 53 or tag in (80, 103, 104, 105, 121, 122, 123,
                                            167, 172, 173, 192, 193, 194, 195, 196):
                pop()
                push(fresh())
            elif 54 <= tag <= 62:
                pop()
                pop()
            elif tag == 65:
                push(z.IntVal(arg % WORD))
            elif tag == 66:
                push(fresh())
            elif tag == 69:
                push(z.If(pop() == 0, 1, 0))
            elif 70 <= tag <= 90 or 106 <= tag <= 138:
                b, a = pop(), pop()
                push(arithmetic(tag, a, b, fresh))
            else:
                raise Refused(f"unsupported opcode {tag:x}")


def solver_for(guard):
    solver = z.Solver()
    solver.set(timeout=TIMEOUT_MS)
    solver.add(guard)
    return solver


def maximize(guard, score):
    opt = z.Optimize()
    opt.set(timeout=TIMEOUT_MS)
    opt.add(guard)
    obj = opt.maximize(val(score))
    result = opt.check()
    need(result != z.unknown, "optimization timeout")
    if result == z.unsat:
        return None
    upper = obj.upper()
    need(z.is_int_value(upper), "nonintegral or unbounded maximum")
    return upper.as_long()


def longest(nodes, arcs, values):
    """Max payment due along a path. Reject positive-cost cycles."""
    r = dict(values)
    for _ in nodes:
        changed = False
        for src, dst, w in arcs:
            if dst in r and (src not in r or r[src] < w + r[dst]):
                r[src] = w + r[dst]
                changed = True
        if not changed:
            return r
    if any(dst in r and (src not in r or r[src] < w + r[dst]) for src, dst, w in arcs):
        return None
    return r


class Search:
    def __init__(self, entry, limit, verbose=False):
        need(0 <= limit < WORD, "length domain")
        self.log = (lambda *args: print(*args, file=sys.stderr)) if verbose else (lambda *args: None)
        self.code = compact(entry.code)
        self.xs = tuple(z.Int(f"x{i}") for i in range(len(entry.widths)))
        self.stop = {pc+1: op.stop for pc, op in enumerate(self.code) if op.tag == 3}
        self.heads = list(self.stop)
        self.written = {h: {op.arg for op in self.code[h:stop] if op.tag in (33, 34)}
                        for h, stop in self.stop.items()}
        self.edges = [p for h in [START] + self.heads
                      for p in paths(entry, limit, self.code, self.stop, self.xs, h)]
        self.live = live_in(self.edges, self.xs)
        self.depth = max(p.cost for p in self.edges) + 1
        self.facts = defaultdict(list)
        self.coeff = defaultdict(lambda: defaultdict(int))
        self.pred = {}
        self.solver = lru_cache(maxsize=64)(solver_for)
        self.domain = z.And(*[z.And(x >= 0, x < WORD) for x in self.xs])

    def guard(self, p):
        return z.And(p.guard, *[self.pred[f] for f in self.facts[p.src]])

    def counters(self, h):
        """Recognize constant-stride updates local to this loop."""
        out = {}
        pc = h
        while pc + 3 < self.stop[h]:
            a, b, c, d = self.code[pc:pc+4]
            if a.tag == 3:
                pc = a.stop
                continue
            if (a.tag == 32 and b.tag == 65 and c.tag in (106, 107)
                    and d.tag in (33, 34) and d.arg == a.arg):
                step = b.arg if c.tag == 106 else -b.arg
                out[f"x{a.arg}"] = step
            pc += 1
        return out

    def relations(self, h):
        """Try offsets, common-stride equalities and complementary counters.

        An inner cut can see the parent counters out of phase by one step.
        Filtering discards candidates invalid for any entry or transition.
        """
        live = {f"x{i}" for i in self.live[h]}
        for k in self.heads:
            if not k <= h < self.stop[k]:
                continue
            updates = self.counters(k)
            stable = sorted(self.live[k] - self.written[k])
            for x, step in updates.items():
                if x not in live:
                    continue
                if step > 1:
                    yield ("eq", ("mod", x, step), 0)
                    # A != exit needs both cursors aligned. Subject all
                    # proposed congruences to the same induction checks.
                    for i in stable:
                        if f"x{i}" in live:
                            yield ("eq", ("mod", f"x{i}", step), 0)
                            # A negated endpoint can be tested by adding
                            # the cursor and comparing the result to zero.
                            yield ("le", ("add", x, f"x{i}"), WORD)
                for y, stride in updates.items():
                    if x == y or stride != 1 or y not in live:
                        continue
                    if step == 1:
                        yield ("le", x, ("add", y, 1))
                    if step > 1:
                        yield ("eq", x, ("mul", step, y))
                        yield ("eq", ("add", x, step), ("mul", step, y))
                    if step == -1:
                        for i in stable:
                            if f"x{i}" in live:
                                yield ("eq", ("add", x, y), f"x{i}")
                                yield ("eq", ("add", ("add", x, y), 1), f"x{i}")

    def thresholds(self, h):
        """Try loop limits mentioned by branch comparisons, including !=."""
        for p in self.edges:
            if p.dst != h:
                continue
            for condition in p.tests:
                # Branch conditions compare the top word against zero.
                for value in condition.children():
                    if not z.is_app_of(value, z.Z3_OP_ITE):
                        continue
                    test = value.arg(0)
                    if test.num_args() != 2:
                        continue
                    a, b = test.children()
                    if z.is_int_value(a):
                        a, b = b, a
                    if z.is_int_value(b) and b.as_long() > 0:
                        for i in sorted(self.live[h] & self.written[h]):
                            if p.out[i].eq(a):
                                yield ("lt", f"x{i}", b.as_long())
                                yield ("le", f"x{i}", b.as_long())

    def candidates(self):
        """Propose bounds on incoming locals in forward order.

        Individual bounds can be too strong because this ignores back edges.
        Inductiveness filtering then drops them, including dependent guesses.
        """
        # Keep first-entry bounds on modified locals out of forward propagation.
        # A zero initializer, for example, need not survive the first iteration.
        initial = defaultdict(list)
        for h in self.heads:
            incoming = [p for p in self.edges if p.dst == h and p.src < h]
            stable = sorted(self.live[h] - self.written[h])
            guards = [self.guard(p) for p in incoming]
            for i in sorted(self.live[h]):
                if any(self.solver(g).check(p.out[i] == WORD-1) == z.sat
                       for p, g in zip(incoming, guards)):
                    continue
                bounds = [maximize(g, p.out[i]) for p, g in zip(incoming, guards)]
                b = max((u for u in bounds if u is not None), default=WORD-1)
                if i in stable and WORD//2 <= b < WORD-1:
                    lower = [maximize(g, -p.out[i]) for p, g in zip(incoming, guards)]
                    floor = -max((v for v in lower if v is not None), default=0)
                    if floor >= WORD//2:
                        f = ("le", floor, f"x{i}")
                        self.facts[h].append(f)
                        self.pred[f] = expr(f, self.xs)
                if b < WORD-1:
                    f = ("le", f"x{i}", b)
                    if i in stable:
                        self.facts[h].append(f)
                        self.pred[f] = expr(f, self.xs)
                    else:
                        for k in self.heads:
                            if h <= k < self.stop[h] and i in self.live[k]:
                                initial[k].append(f)
            # Remember the dividend/quotient relation beyond this cut.
            for p in incoming:
                for i in stable:
                    q = p.out[i]
                    if not z.is_idiv(q) or not z.is_int_value(q.arg(1)):
                        continue
                    a, d = q.arg(0), q.arg(1).as_long()
                    if z.is_mod(a):
                        a = a.arg(0)
                    for j in stable:
                        if j != i and p.out[j].eq(a):
                            f = ("le", f"x{j}", ("add", ("mul", d, f"x{i}"), d-1))
                            self.facts[h].append(f)
                            self.pred[f] = expr(f, self.xs)

        for h in self.heads:
            names = [f"x{i}" for i in sorted(self.live[h])]
            self.facts[h].extend(initial[h])
            self.facts[h].extend(self.relations(h))
            self.facts[h].extend(self.thresholds(h))
            for x in names:
                self.facts[h].append(("lt", 0, x))
                for y in names:
                    if x != y:
                        self.facts[h].extend([("lt", x, y), ("le", x, y)])
            self.facts[h] = list(dict.fromkeys(self.facts[h]))
            for f in self.facts[h]:
                if f not in self.pred:
                    self.pred[f] = expr(f, self.xs)

    def close(self, facts, changed):
        """Delete guesses refuted by one transfer until the rest are inductive."""
        while changed:
            src = changed.pop(0)
            pre = z.And(*[self.pred[f] for f in facts[src]])
            for p in self.outgoing[src]:
                if p.dst == END and p.paid is None:
                    continue
                for f in facts[p.dst]:
                    if f not in p.outcomes:
                        p.outcomes[f] = expr(f, p.out)
                while True:
                    post = [p.outcomes[f] for f in facts[p.dst]]
                    if p.paid is not None:
                        post.append(p.paid)
                    if not post:
                        break
                    solver = self.solver(p.guard)
                    result = solver.check(pre, z.Not(z.And(*post)))
                    if result == z.unsat:
                        break
                    need(result == z.sat, "induction search timeout")
                    model = solver.model()

                    def holds(test):
                        return z.is_true(model.eval(test, model_completion=True))

                    if p.paid is not None and not holds(p.paid):
                        return False
                    keep = [f for f in facts[p.dst] if holds(p.outcomes[f])]
                    need(len(keep) < len(facts[p.dst]), "failed to remove a candidate")
                    facts[p.dst] = keep
                    if p.dst not in changed:
                        changed.append(p.dst)
        return True

    def houdini(self):
        self.candidates()
        self.outgoing = defaultdict(list)
        for p in self.edges:
            self.outgoing[p.src].append(p)
        self.close(self.facts, [START] + self.heads)
        for h in self.heads:
            self.log("invariants", h, self.facts[h])
        for p in self.edges:
            p.active = self.guard(p)

    def linear(self, h, env):
        return sum(c * env[i] for i, c in self.coeff[h].items() if c)

    def balance(self, p):
        return p.cost + self.linear(p.dst, p.out) - self.linear(p.src, self.xs)

    def arcs(self, nodes):
        for p in self.edges:
            if p.src in nodes and p.dst in nodes:
                w = maximize(p.active, self.balance(p))
                if w is not None:
                    yield p, w

    def rate(self, nodes, arcs, i, sign):
        """Find the least scale that pays every cycle in this region.

        The signed counter must never increase. Each strict decrease buys
        at least one unit. Sum of positive path weights therefore suffices
        as the search upper limit whenever a solution exists.
        """
        moves = []
        for p, base in arcs:
            delta = 0 if p.out[i].eq(self.xs[i]) else maximize(p.active, sign * (p.out[i] - self.xs[i]))
            if delta > 0:
                return None
            moves.append((p.src, p.dst, base, delta))
        zero = {node: 0 for node in nodes}

        def works(k):
            weights = [(a, b, w + k*d) for a, b, w, d in moves]
            return longest(nodes, weights, zero) is not None

        lo, hi = 0, sum(max(w, 0) for _, w in arcs)
        if not works(hi):
            return None
        while lo < hi:
            mid = (lo + hi) // 2
            if works(mid):
                hi = mid
            else:
                lo = mid+1
        return lo

    def rank(self):
        """Choose a monotone local for each loop, from inner to outer."""
        for h in reversed(self.heads):
            nodes = [j for j in self.heads if h <= j < self.stop[h]]
            arcs = list(self.arcs(nodes))
            if longest(nodes, [(p.src, p.dst, w) for p, w in arcs], {k: 0 for k in nodes}):
                continue
            choices = []
            for i in sorted(self.live[h] & self.written[h]):
                for sign in (-1, 1):
                    rate = self.rate(nodes, arcs, i, sign)
                    if rate is None:
                        continue
                    g = z.And(self.domain, *[self.pred[f] for f in self.facts[h]])
                    spread = maximize(g, self.xs[i]) + maximize(g, -self.xs[i])
                    choices.append((rate*(spread+1), i, sign*rate))
            self.log("ranks", h, choices)
            need(choices, f"no monotone ranking at {h}")
            _, i, c = min(choices)
            for j in nodes:
                self.coeff[j][i] += c

        # With slopes fixed, B(src) >= B(dst) + max(cost + L(dst) - L(src)).
        # Solve these difference constraints by longest paths to the exit.
        nodes = [START, END] + self.heads
        arcs = [(p.src, p.dst, w) for p, w in self.arcs([START] + self.heads)]
        for h in [START] + self.heads:
            g = z.And(self.domain, *[self.pred[f] for f in self.facts[h]])
            worst = maximize(g, -self.linear(h, self.xs))
            if worst is None:
                continue
            # Only a terminal path beating the current estimate can raise it.
            best = worst
            tails = [p for p in self.outgoing[h] if p.dst == END]
            for p in sorted(tails, key=lambda p: -p.cost):
                if p.cost + worst <= best:
                    break
                w = maximize(p.active, self.balance(p))
                if w is not None:
                    best = max(best, w)
            arcs.append((h, END, best))
        self.base = longest(nodes, arcs, {END: 0})
        need(self.base is not None, "positive residual cycle")
        for k in nodes:
            self.base.setdefault(k, 0)

    def minimize(self):
        """Drop a fact and any facts it supported if all bills remain valid."""
        for p in self.edges:
            dst = self.base[p.dst] + self.linear(p.dst, p.out)
            src = self.base[p.src] + self.linear(p.src, self.xs)
            p.paid = z.And(src >= p.cost, src >= p.cost + dst)
        need(self.close(self.facts, [START] + self.heads), "unproved transfer")

        for h in self.heads:
            for f in sorted(self.facts[h], key=lambda f: -len(str(f))):
                if f not in self.facts[h]:
                    continue
                facts = self.facts.copy()
                facts[h] = [g for g in facts[h] if g != f]
                if self.close(facts, [h]):
                    self.facts = facts

    def run(self):
        self.houdini()
        self.rank()
        self.minimize()
        points = []
        for h in self.heads:
            bill = [self.base[h]] + [[i, c] for i, c in sorted(self.coeff[h].items()) if c]
            points.append({"pc": h, "facts": self.facts[h], "bill": bill})
        return {"budget": self.base[START], "depth": self.depth, "points": points}


def propose(entry, limit, verbose=False):
    return Search(entry, limit, verbose).run()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("module", help="Wasm binary or - for stdin")
    parser.add_argument("limit", type=int, help="upper bound on the first unsigned i32 argument")
    parser.add_argument("-v", "--verbose", action="store_true")
    args = parser.parse_args()
    try:
        if args.module == "-":
            data = sys.stdin.buffer.read(65537)
        else:
            with Path(args.module).open("rb") as source:
                data = source.read(65537)
        print(json.dumps(propose(decode(data), args.limit, args.verbose)))
    except (Refused, OSError, subprocess.TimeoutExpired) as exc:
        print(json.dumps({"failure": str(exc)}))
        sys.exit(1)
