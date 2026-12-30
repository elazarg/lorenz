"""Proof regressions using the actual Wasm decoder and Lean kernel."""
import subprocess
import unittest

from check import build, check, Refusal
from emit import proof


def wasm(code):
    src = f'(module (func (export "run") (param i32) (result i32) {code}))'
    return subprocess.check_output(["wat2wasm", "-", "--output=-"], input=src.encode())


def countdown(instruction="i32.const 1 i32.sub"):
    return wasm(f"""block local.get 0 i32.eqz br_if 0
        loop local.get 0 {instruction} local.tee 0 br_if 0 end
        end local.get 0""")


# At a taken back edge the loop opener is already paid. The remaining
# bill buys five instructions per iteration and the final local.get.
POINT = {"pc": 5, "facts": [["lt", 0, "x0"]], "bill": [1, [0, 5]]}
HINT = {"budget": 46, "depth": 7, "points": [POINT]}


class Certificates(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build()

    def test_witness(self):
        raw = countdown()
        receipt, text = check(raw, 8, HINT)
        self.assertEqual(receipt["instructions"], 46)
        self.assertEqual(text, proof(raw, 8, HINT))

    def test_wrong_obligations(self):
        raw = countdown()
        for label, guest, n, hint in [
                ("short", raw, 8, dict(HINT, budget=45)),
                ("larger domain", raw, 9, HINT),
                ("missing cut", raw, 8, dict(HINT, points=[])),
                ("short depth", raw, 8, dict(HINT, depth=2)),
                ("false invariant", raw, 8, dict(HINT, points=[dict(POINT, facts=[["lt", "x0", 7]])])),
                ("same-size change", countdown("i32.const 0 i32.sub"), 8, HINT)]:
            with self.subTest(label=label), self.assertRaisesRegex(Refusal, "no checked proof"):
                check(guest, n, hint)

    def test_straight_line(self):
        receipt, _ = check(wasm("local.get 0"), 2**32 - 1, {"budget": 1, "depth": 2, "points": []})
        self.assertEqual(receipt["instructions"], 1)

    def test_fixed_syntax(self):
        for value in ["0\nend", 1.5, -7, False]:
            with self.subTest(value=value), self.assertRaises(ValueError):
                proof(b"abc", 2, dict(HINT, depth=value))


if __name__ == "__main__":
    unittest.main()
