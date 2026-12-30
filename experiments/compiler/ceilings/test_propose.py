"""Small bytecode regressions for the untrusted proposal search."""
import json
import unittest

import z3 as z

from propose import START, END, Search, expr, propose
from binary import Entry, Reader, Refused, instructions


def entry(hex_body):
    """One i32 argument, one zero local, an unknown global and an import."""
    code = instructions(Reader(bytes.fromhex(hex_body)), 1)
    return Entry((32,), (32, 32), [((), (32,))], [32], code)


def replay(program, limit, output):
    """Check the serialized output with fresh solvers and truncated Nat bills."""
    graph = Search(program, limit)
    points = {p["pc"]: p for p in output["points"]}
    if list(points) != graph.heads or output["depth"] < graph.depth:
        return False

    def terms(pc, env):
        if pc == START:
            return [], output["budget"]
        if pc == END:
            return [], 0
        point = points[pc]
        facts = [expr(f, env) for f in point["facts"]]
        base, *terms = point["bill"]
        value = base + sum(c * env[i] for i, c in terms)
        return facts, z.If(value >= 0, value, 0)

    for path in graph.edges:
        pre, due = terms(path.src, graph.xs)
        post, left = terms(path.dst, path.out)
        s = z.Solver()
        s.set(timeout=5000)
        s.add(path.guard, *pre, z.Not(z.And(*post, path.cost + left <= due)))
        result = s.check()
        if result == z.unknown:
            raise AssertionError(s.reason_unknown())
        if result != z.unsat:
            return False
    return True


class Proposals(unittest.TestCase):
    def check_body(self, body, budget, limit=8):
        program = entry(body)
        result = json.loads(json.dumps(propose(program, limit)))
        self.assertEqual(result["budget"], budget)
        self.assertTrue(replay(program, limit, result))
        self.assertFalse(replay(program, limit, dict(result, budget=budget-1)))
        return result["points"]

    def test_delimiters_and_return(self):
        self.check_body("41 00 0b", 1)
        self.check_body("41 00 0f 0b", 2)
        self.check_body("02 40 01 0b 41 00 0b", 3)

    def test_guarded_countdown(self):
        body = "02 40 20 00 45 0d 00 03 40 20 00 41 7f 6a 22 00 0d 00 0b 0b 41 00 0b"
        cuts = self.check_body(body, 46)
        self.assertEqual([p["pc"] for p in cuts], [5])
        self.check_body(body, 5, 0)

    def test_fixed_limits(self):
        for compare in ["47", "49"]:  # i32.ne or i32.lt_u
            self.check_body(f"03 40 20 01 41 01 6a 22 01 41 0a {compare} 0d 00 0b 41 00 0b", 72)

    def test_nested_countdown(self):
        # The inner counter starts at the current value of the outer one.
        body = ("02 40 20 00 45 0d 00 03 40 20 00 21 01 03 40 "
                "20 01 41 7f 6a 22 01 0d 00 0b 20 00 41 7f 6a 22 00 0d 00 0b 0b 41 00 0b")
        cuts = self.check_body(body, 390)
        self.assertEqual([p["pc"] for p in cuts], [5, 8])
        self.assertEqual({i for i, _ in cuts[1]["bill"][1:]}, {0, 1})

    def test_aligned_endpoints(self):
        # Loop by fours up to n rounded down. Compare either against the
        # endpoint itself or by adding its two's complement to the cursor.
        aligned = ("20 00 41 7c 71 21 00 02 40 20 00 45 0d 00 03 40 "
                   "20 01 41 04 6a 22 01 20 00 47 0d 00 0b 0b 41 00 0b")
        negative = ("02 40 20 00 41 04 49 0d 00 41 00 20 00 41 7c 71 6b 21 00 "
                    "41 04 21 01 03 40 20 01 41 04 6a 22 01 20 00 6a 41 04 "
                    "47 0d 00 0b 0b 41 00 0b")
        for body, quote in [(aligned, 57), (negative, 84)]:
            self.check_body(body, quote, 24)
            # Remove the mask. For n=5 equality can never be reached.
            with self.assertRaises(Refused):
                propose(entry(body.replace("41 7c 71 ", "")), 24)

    def test_unbounded_loops(self):
        # Unconditional, argument, global, load, import.
        for branch in ("0c 00", "20 00 0d 00", "23 00 0d 00",
                       "41 00 28 02 00 0d 00", "10 00 0d 00"):
            with self.subTest(branch=branch), self.assertRaises(Refused):
                propose(entry(f"03 40 {branch} 0b 41 00 0b"), 8)


if __name__ == "__main__":
    unittest.main()
