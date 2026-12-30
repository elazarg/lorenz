"""Fast Lorenz replay of selected observations from the native comparison."""
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

from replay import ROOT, predict, ranges

LORENZ = ROOT / ".lake/build/bin/lorenz"


class Refusals(unittest.TestCase):
    def setUp(self):
        folder = TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.path = Path(folder.name) / "model.lor"

    def moves(self, bits):
        return [cost for _, cost in predict(LORENZ, self.path, bits)]

    def require(self, allowance):
        # The most recent call to moves wrote the corresponding closed pool.
        return subprocess.run([LORENZ, "require", self.path, "30", "0",
                               "--spends", f"Moves=0..{allowance}"],
                              text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)

    def test_first_uniform_capacity(self):
        self.assertEqual(ranges(self.moves("0001")), [(0, 9), (1, 11), (2, 16), (4, 12)])
        result = self.require(12)
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assertIn("minimum cells=6 for all larger pools", result.stdout)

    def test_only_interior_grants_fit(self):
        costs = self.moves("01110001")
        self.assertEqual([i for i, c in enumerate(costs) if c <= 20], [4, 5, 6, 7])
        result = self.require(20)
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn("no sufficient minimum storage", result.stdout)

    def test_same_length_rules_out_every_fixed_grant(self):
        halves = self.moves("0" * 2048 + "1" * 2048)
        self.assertEqual(ranges([c <= 10500 for c in halves]),
                         [(0, True), (512, False), (4096, True)])
        waiting = self.moves("0" * 4096)
        alternating = self.moves("01" * 2048)
        self.assertEqual(min(waiting[4096:]), 12289)
        self.assertEqual(min(alternating[:4096]), 11265)


if __name__ == "__main__":
    unittest.main()
