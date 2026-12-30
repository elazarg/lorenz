"""Inductive guest loop ceilings over 32-bit words. Small research prototype."""
from collections import defaultdict
from dataclasses import dataclass, replace
import json
import sys
from pathlib import Path

import z3 as z
from binary import decode, need, Refused


TRIPS = 65536


def bv(n, bits=32):
    return z.BitVecVal(n, bits)


def fresh(bits):
    return z.FreshConst(z.BitVecSort(bits))


def flag(test):
    return z.If(test, bv(1), bv(0))


def compare(op, a, b):
    if op == 0:
        return a == b
    if op == 1:
        return a != b
    return (lambda a, b: a < b, z.ULT, lambda a, b: a > b, z.UGT,
            lambda a, b: a <= b, z.ULE, lambda a, b: a >= b, z.UGE)[op-2](a, b)


def binary(op, a, b):
    if op == 0:
        return a + b
    if op == 1:
        return a - b
    if op == 2:
        return a * b
    # Extending a trapping path with an arbitrary suffix also bounds its prefix.
    if op == 3:
        return a / b
    if op == 4:
        return z.UDiv(a, b)
    if op == 5:
        return z.SRem(a, b)
    if op == 6:
        return z.URem(a, b)
    if op == 7:
        return a & b
    if op == 8:
        return a | b
    if op == 9:
        return a ^ b
    shift = b & (a.size() - 1)
    if op == 10:
        return a << shift
    if op == 11:
        return a >> shift
    if op == 12:
        return z.LShR(a, shift)
    return (z.RotateLeft if op == 13 else z.RotateRight)(a, shift)


@dataclass(frozen=True)
class State:
    guard: z.BoolRef
    slots: tuple
    stack: tuple = ()

    def under(self, cond):
        return replace(self, guard=z.And(self.guard, cond))


def join(left, right):
    if left is None:
        return right
    choose = z.FreshBool()

    def merge(xs, ys):
        return tuple(a if a.eq(b) else z.If(choose, a, b) for a, b in zip(xs, ys, strict=True))

    return State(z.If(choose, left.guard, right.guard),
                 merge(left.slots, right.slots), merge(left.stack, right.stack))


def plain(entry, state, op):
    s, regs = list(state.stack), state.slots
    b, i = op.tag, op.arg
    pop = s.pop
    if b == 1:
        pass
    elif b == 16:
        args, res = entry.imports[i]
        for _ in args:
            pop()
        s.extend(fresh(bits) for bits in res)
    elif b in (26, 36):
        pop()
    elif b == 27:
        test, y, x = pop(), pop(), pop()
        s.append(z.If(test != 0, x, y))
    elif b == 32:
        s.append(regs[i])
    elif b in (33, 34):
        regs = regs[:i] + (s[-1],) + regs[i+1:]
        if b == 33:
            pop()
    elif b == 35:
        s.append(fresh(entry.globals[i]))
    elif 40 <= b <= 53:
        pop()
        s.append(fresh(32 if b == 40 or 44 <= b <= 47 else 64))
    elif 54 <= b <= 62:
        pop()
        pop()
    elif b in (65, 66):
        s.append(bv(i, 32 if b == 65 else 64))
    elif b in (69, 80):
        s.append(flag(pop() == 0))
    elif 70 <= b <= 90:
        y, x = pop(), pop()
        s.append(flag(compare(b - (70 if b < 80 else 81), x, y)))
    elif b in (103, 104, 105, 121, 122, 123):
        s.append(fresh(pop().size()))
    elif 106 <= b <= 138:
        y, x = pop(), pop()
        s.append(binary(b - (106 if b < 121 else 124), x, y))
    elif b == 167:
        s.append(z.Extract(31, 0, pop()))
    elif b in (172, 173):
        s.append((z.SignExt if b == 172 else z.ZeroExt)(32, pop()))
    elif 192 <= b <= 196:
        x = pop()
        bits = (8, 16, 8, 16, 32)[b-192]
        s.append(z.SignExt(x.size()-bits, z.Extract(bits-1, 0, x)))
    else:
        raise Refused(f"cannot step {b:x}")
    return State(state.guard, regs, tuple(s))


def live_in(code):
    """Used only to propose fewer invariants. All modified locals are still fresh."""
    live = [set() for _ in range(len(code) + 1)]
    changed = True
    while changed:
        changed = False
        for i, op in reversed(list(enumerate(code))):
            uses = set()
            if op.tag not in (0, 5, 12, 15):
                uses.update(live[i+1])
            if op.target != -1:
                uses.update(live[op.target])
            if op.tag == 32:
                uses.add(op.arg)
            elif op.tag in (33, 34):
                uses.discard(op.arg)
            if uses != live[i]:
                live[i] = uses
                changed = True
    return live


class Analyzer:
    def __init__(self, entry, limit, verbose=False):
        need(0 <= limit < TRIPS, "length domain")
        self.entry = entry
        self.limit = limit
        self.n = z.BitVec("length", 32)
        self.live = live_in(entry.code)
        self.calls = self.visits = 0
        self.verbose = verbose
        self.bounds = {}

    def log(self, *xs):
        if self.verbose:
            print(*xs, file=sys.stderr)

    def walk(self, lo, hi, initial):
        """Interpret one pass, returning exits and all back edges separately."""
        queue, exits = {lo: initial}, {}
        code = self.entry.code
        for pc in range(lo, hi):
            if pc not in queue:
                continue
            self.visits += 1
            need(self.visits <= 50000, "analysis budget")
            op, st = code[pc], queue.pop(pc)

            def push(addr, state):
                dst = exits if addr <= pc or addr >= hi else queue
                dst[addr] = join(dst.get(addr), state)

            if op.tag in (0, 15):
                continue
            if op.tag in (2, 3, 5, 11):
                need(not st.stack or pc == len(code)-1, "nonempty label stack")
                if op.tag == 3:
                    for target, out in self.loop(pc, st).items():
                        push(target, out)
                else:
                    push(op.target if op.tag == 5 else pc+1, st)
            elif op.tag == 12:
                push(op.target, replace(st, stack=()))
            elif op.tag in (4, 13):
                v = st.stack[-1]
                st = replace(st, stack=st.stack[:-1])
                need(op.tag == 13 or not st.stack, "nonempty stack below if")
                branch = v != 0 if op.tag == 13 else v == 0
                push(op.target, replace(st.under(branch), stack=()))
                push(pc+1, st.under(z.Not(branch)))
            else:
                push(pc+1, plain(self.entry, st, op))
        return exits

    def query(self, pre, test):
        self.calls += 1
        need(self.calls <= 4000, "query budget")
        solver = z.SolverFor("QF_BV")
        solver.set(timeout=8000)
        solver.add(pre, test)
        result = solver.check()
        need(result != z.unknown, f"solver {solver.reason_unknown()}")
        model = solver.model() if result == z.sat else None
        return model

    def filter(self, solver, facts):
        """Discard suggestions falsified by a model until all survivors follow."""
        todo = list(range(len(facts)))
        while todo:
            model = self.query(solver, z.Not(z.And([facts[i] for i in todo])))
            if model is None:
                break
            keep = [i for i in todo if z.is_true(model.eval(facts[i], model_completion=True))]
            need(len(keep) < len(todo), "model did not remove a candidate")
            todo = keep
        return todo

    def guesses(self, written, used, start, step, k):
        # Propose relations only. A single counterexample eliminates a guess.
        for i in sorted(written & used):
            if step[i].size() != 32:
                continue
            init, x = start[i], step[i]
            yield x == init
            for stride in (1, -1, 2, 3, 4, 8, 12):
                yield x == init + stride*k
            yield z.ULE(x-init, k)
            yield z.ULE(init-x, k)
            yield z.ULE(k, x-init)
            yield z.ULE(x, self.n)
            yield z.ULE(x, z.LShR(self.n, 1))
            yield z.UGT(x, 0)
            yield z.ULE(k, x)
            for j in sorted(used - written):
                if step[j].size() == 32:
                    yield z.ULT(x, step[j])

    def loop(self, pos, start):
        """Induct on the count of previously taken back edges at this header."""
        need(not start.stack, "nonempty loop stack")
        code, head = self.entry.code, pos+1
        stop = code[pos].stop
        written = {o.arg for o in code[head:stop] if o.tag in (33, 34)}
        used = self.live[head]
        k = fresh(32)
        regs = tuple(fresh(x.size()) if i in written else x for i, x in enumerate(start.slots))
        xs = list(self.guesses(written, used, start.slots, regs, k))

        def at(values, index):
            subs = [(k, index)] + [(regs[i], values[i]) for i in sorted(written)]
            return [z.simplify(z.substitute(expr, *subs)) for expr in xs]

        keep = self.filter(start.guard, at(start.slots, bv(0)))
        xs = [xs[i] for i in keep]
        while True:
            before = State(z.And(start.guard, z.ULT(k, TRIPS), *xs), regs)
            exits = self.walk(head, stop, before)
            back = exits.pop(head, None)
            if back is None:
                self.bounds[pos] = [1] * (self.limit + 1)
                return exits
            need(not back.stack, "nonempty back edge")
            solver = back.guard
            keep = self.filter(solver, at(back.slots, k+1))
            if len(keep) == len(xs):
                break
            xs = [xs[i] for i in keep]
        # Every entrance satisfies xs with k=0. Each back edge preserves xs.
        # Reject if the last representable iteration might take a back edge.
        self.log("loop", pos, "modified", sorted(used & written), "invariants", len(xs))
        need(self.query(solver, k == TRIPS-1) is None, f"unproved loop at {pos}")
        self.bounds[pos] = self.prices(start.guard, back.guard, k+1)
        self.log("charged", pos, "max", max(self.bounds[pos]))
        return exits

    def prices(self, entered, back, previous):
        # The path reaching the first iteration and every path reaching a later one.
        n = self.n
        solver = z.BoolVal(True)
        best = [TRIPS] * (self.limit+1)
        def try_bound(expr, evaluate):
            test = z.Or(z.And(entered, expr == 0), z.And(back, z.UGE(previous, expr)))
            if self.query(solver, test) is not None:
                return
            for i, old in enumerate(best):
                best[i] = min(old, evaluate(i))

        for div, pad in [(2, 0), (2, 1), (1, 0), (1, 1)]:
            expr = z.LShR(n+pad, 1) if div == 2 else n+pad
            try_bound(expr, lambda x: (x+pad)//div)
        for exp in range(16):
            limit = 1 << exp
            if limit >= max(best):
                break
            try_bound(bv(limit), lambda _: limit)
            if max(best) == limit:
                break
        return best

    def run(self):
        e = self.entry
        regs = tuple([self.n] + [fresh(bits) for bits in e.params[1:]] +
                     [bv(0, bits) for bits in e.widths[len(e.params):]])
        self.walk(0, len(e.code), State(z.ULE(self.n, self.limit), regs))
        # Charge every non-delimiter at most once per containing iteration.
        # Ignoring mutually exclusive paths is conservative.
        parents = []
        groups = defaultdict(int)
        for pos, op in enumerate(e.code):
            while parents and pos == e.code[parents[-1]].stop:
                parents.pop()
            if op.tag not in (5, 11):
                groups[tuple(parents)] += 1
            if op.tag == 3:
                parents.append(pos)
        rows = [0] * (self.limit+1)
        for path, count in groups.items():
            if all(pc in self.bounds for pc in path):
                for i in range(len(rows)):
                    cost = count
                    for pc in path:
                        cost *= self.bounds[pc][i]
                    rows[i] += cost
        need(0 < min(rows) and max(rows) < 2**32, "unmeterable ceiling")
        self.log("queries", self.calls, "steps", self.visits)
        return rows


if __name__ == "__main__":
    raw = sys.stdin.buffer.read(65537) if sys.argv[1] == "-" else Path(sys.argv[1]).read_bytes()
    try:
        checker = Analyzer(decode(raw), int(sys.argv[2]), "-v" in sys.argv)
        answer = checker.run()
    except Refused as e:
        answer = {"failure": str(e)}
    print(json.dumps(answer))
