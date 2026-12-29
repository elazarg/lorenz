"""Generate programs of a chosen length for the prediction ladder.

The programs are stored in `programs/`. Running this file writes them again.

Generation uses a fixed seed. A program is kept if the checker answers every
question about it, and for the every-size question only if larger memory makes
some minimum draw go up.
"""

from pathlib import Path
import random
from tempfile import TemporaryDirectory

import bench

LENGTHS = {"estimate": (10, 20, 40, 80, 160, 320), "sizes": (10, 20, 40, 80, 160)}
PROGRAMS = Path(__file__).parent / "programs"
COPIES = 3


class Writer:
    def __init__(self, rng, length):
        self.rng, self.left = rng, length
        self.lines, self.arrays, self.words, self.names = [], [], [], 0

    def add(self, depth, text):
        self.lines.append("  " * depth + text)

    def word(self):
        """A short word expression over live names."""
        r = self.rng
        atoms = [str(r.randint(1, 30)), *self.words, *(f"len({a})" for a in self.arrays)]
        if r.random() < .5:
            return r.choice(atoms)
        return f"{r.choice(atoms)} {r.choice('+*-')} {r.choice(atoms)}"

    def new(self, depth, kind):
        self.names += 1
        name = f"{'a' if kind == 'array' else 'w'}{self.names}"
        self.add(depth, f"array {name};" if kind == "array" else f"word {name} = {self.word()};")
        (self.arrays if kind == "array" else self.words).append(name)
        self.left -= 1

    def simple(self, depth):
        """One statement that keeps the set of live owners."""
        r = self.rng
        self.left -= 1
        roll = r.random()
        if roll < .6 or not self.words:
            self.add(depth, f"push {r.choice(self.arrays)} {self.word()};")
        elif roll < .75:
            self.add(depth, f"trim {r.choice(self.arrays)};")
        else:
            self.add(depth, f"set {r.choice(self.words)} = {self.word()};")

    def some(self, depth, most):
        for _ in range(self.rng.randint(1, most)):
            self.simple(depth)

    def statement(self):
        r = self.rng
        roll = r.random()
        if len(self.arrays) < 2 or (roll < .08 and len(self.arrays) < 4):
            self.new(1, "array")
        elif not self.words or (roll < .13 and len(self.words) < 3):
            self.new(1, "word")
        elif roll < .20 and len(self.arrays) > 2:
            self.left -= 1
            self.add(1, f"drop {self.arrays.pop(r.randrange(len(self.arrays)))};")
        elif roll < .32:
            self.left -= 1
            self.add(1, f"repeat {r.randint(2, 4)} {{")
            self.some(2, 2)
            self.add(1, "}")
        elif roll < .44:
            self.left -= 1
            self.add(1, f"if {self.word()} {r.choice(['<', '>', '=='])} {r.randint(1, 20)} {{")
            self.some(2, 2)
            self.add(1, "} else {")
            self.some(2, 2)
            self.add(1, "}")
        elif roll < .66:
            self.left -= 1
            a = r.choice(self.arrays)
            self.add(1, f"issue {a} {r.randint(1, 4)};")
            self.add(1, f"match {a} {{")
            self.add(1, f"  left {{ fill {a} {self.word()}; }}" if r.random() < .7 else f"  left {{ cancel {a}; }}")
            self.add(1, "  right {")
            self.some(3, 2)
            self.add(1, "  }")
            self.add(1, "}")
        elif roll < .72:
            self.left -= 1
            w = r.choice(self.words)
            self.add(1, f"for x in {r.choice(self.arrays)} upto {r.randint(2, 5)} {{ set {w} = {w} + x; }}")
        else:
            self.simple(1)

    def program(self):
        while self.left > 0:
            self.statement()
        for name in self.rng.sample(self.arrays + self.words, len(self.arrays + self.words)):
            self.add(1, f"drop {name};")
        return "pool {\n" + "\n".join(self.lines) + "\n}\n"


def rises(ranges):
    draws = [d for *_, d in ranges if d is not None]
    return len(set(draws)) >= 2 and any(b > a for a, b in zip(draws, draws[1:]))


def generate(kind, length):
    """Return COPIES programs of this length for the question."""
    found, seed = [], 0
    while len(found) < COPIES:
        seed += 1
        text = Writer(random.Random(f"{kind}/{length}/{seed}"), length).program()
        with TemporaryDirectory() as tmp:
            folder = Path(tmp)
            (folder / "client.lor").write_text(text)
            code, out, _ = bench.lorenz(folder, "portable" if kind == "estimate" else "explore", "client.lor",
                                        *([] if kind == "estimate" else [1]))
        if kind == "estimate" and not code:
            found.append(text)
        if kind == "sizes" and "..inf draw=" in out and rises(bench.rows(out)):
            found.append(text)
    return found


if __name__ == "__main__":
    PROGRAMS.mkdir(exist_ok=True)
    for kind, lengths in LENGTHS.items():
        for length in lengths:
            for copy, text in enumerate(generate(kind, length), 1):
                (PROGRAMS / f"{kind}-{length}-{copy}.lor").write_text(text)
