"""Predict ordered words with a two-stack model and a sample frame generator."""

from collections import Counter
from itertools import product
from pathlib import Path
from random import Random
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
LORENZ = ROOT / ".lake/build/bin/lorenz"
MAX = (1 << 32) - 1
TERMS = ("x", "y", "0", str(MAX))
SEED = 291229


def invoke(*args, reject=None):
    p = subprocess.run([LORENZ, *map(str, args)], capture_output=True, text=True, timeout=20)
    if reject is None:
        assert p.returncode == 0, (args, p.stdout, p.stderr)
        return p.stdout
    assert p.returncode == 1 and not p.stdout and reject in p.stderr, (args, p.stdout, p.stderr)


def cases():
    for n in range(4):
        for terms in product(TERMS, repeat=n):
            yield "enumerated", [("add", "a", t) for t in terms]
    rng = Random(SEED)
    for _ in range(160):
        sizes = {"a": 0, "b": 0}
        actions = []
        for _ in range(rng.randint(4, 24)):
            a = rng.choice("ab")
            b = "a" if a == "b" else "b"
            op = rng.choice(["push", "add", "move", "trim"] if sizes[a] else ["push", "add"])
            if op in ("push", "add"):
                sizes[a] += 1
                actions.append((op, a, rng.choice(TERMS)))
            else:
                sizes[a] -= 1
                sizes[b] += int(op == "move")
                actions.append((op, a, b))
        yield "mixed", actions


def predict(actions):
    stacks = {"a": [], "b": []}
    body = []
    for op, a, arg in actions:
        if op == "trim":
            body.append(f"trim {a};")
            stacks[a].pop()
        elif op == "move":
            body.append(f"if pop value = {a} {{ push {arg} value; }}")
            stacks[arg].append(stacks[a].pop())
        else:
            body.append(f"push {a} {arg};" if op == "push" else f"call add({a}, {arg});")
            stacks[a].append(arg)
    return body, stacks


def source(body, stacks):
    text = 'use "add.lorlib"; proc edit(array a, array b, word x, word y)\n'
    for name, words in stacks.items():
        text += f"  ensures {name}.contents == {name}.contents ++ [{','.join(words)}]\n"
        text += f"  ensures {name}.length == {name}.length + {len(words)}\n"
    return text + "{\n  " + "\n  ".join(body) + "\n}\n"


def varied(folder):
    (folder / "add.lorlib").write_text("""
        proc add(array dst, word value) ensures dst.contents == dst.contents ++ [value] {
          push dst value;
        }
    """)
    provider, client = folder / "edit.lorlib", folder / "client.lor"
    counts = Counter()
    for group, actions in cases():
        body, stacks = predict(actions)
        provider.write_text(source(body, stacks))
        invoke("check", provider)
        counts[group] += 1
        # Give all four symbolic words distinct values and use nonempty prefixes.
        values = dict(zip(TERMS, [17, 23, 0, MAX]))
        client.write_text("""
          use "edit.lorlib";
          pool { array a; array b; push a 2; push b 3; call edit(a,b,17,23); drop a; drop b; }
        """)
        arrays = [",".join(map(str, [initial, *(values[t] for t in stacks[name])]))
                  for name, initial in [("a", 2), ("b", 3)]]
        invoke("verify", client, 100000, 200, 2, "--drops", *arrays)
        counts["linked"] += 1
        invoke("portable", client, "--suffix", *arrays)
        invoke("portable", client, "--suffix", arrays[1])
        invoke("portable", client, "--suffix", *reversed(arrays), reject="cannot prove suffix=")
        invoke("portable", client, "--drops", *arrays, reject="cannot prove drops=")
        counts["portable"] += 1
        for name, words in stacks.items():
            if not words:
                continue
            i = len(words) // 2
            wrong = words.copy()
            wrong[i] = "y" if words[i] == "x" else "x"
            provider.write_text(source(body, {**stacks, name: wrong}))
            invoke("check", provider, reject=f"cannot prove ensures {name}.contents")
            counts["changed"] += 1
    print("Ordered suffixes", SEED, dict(counts))


def lengths(folder):
    path = folder / "fill.lorlib"
    for n in [0, 1, 2, 3, 4, 8, 16, 31, 32, 33, 63, 64, 65, 4096]:
        # A precondition that forces successful reservation is unnecessary.
        # Each promise applies on just the named tag.
        body = f"""
          proc fillRun(array a, word x) returns ((array | array) a)
              ensures a.left.length == a.length + {n}
              ensures a.right.contents == a.contents
              PROMISE {{
            issue a {n};
            match a {{
              left {{ fill a x; left a array; }}
              right {{ right a array; }}
            }}
          }}
        """

        def contract(terms, reject=None, value="x"):
            clause = "ensures a.left.contents == a.contents ++ [" + ",".join(terms) + "]"
            path.write_text(body.replace("PROMISE", clause).replace("fill a x;", f"fill a {value};"))
            invoke("check", path, reject=reject)

        if n <= 64:
            contract(["x"] * n)
            contract(["x"] * n, None if not n else "cannot prove ensures", value="x + 1")
            if n:
                contract(["x"] * (n - 1) + ["0"], "cannot prove ensures")
        else:
            contract(["x"] * 65, "more than 64 words")
            contract(["x"] * 64, "no equality of initialized words")
            path.write_text(body.replace("PROMISE", ""))
            invoke("check", path)
    print("14 widths from 0 through 4096, preserving lengths across the suffix cutoff.")


def frames(folder):
    """Charge one tick per sample frame, independently of its width."""
    proc, client = folder / "frame.lorlib", folder / "signal.lor"
    counts = Counter()
    for width in [1, 2, 3, 4, 8, 16, 31, 32, 63, 64]:
        terms = ["x", "y"] + [str(i) for i in range(2, width)]
        if width == 1:
            terms = ["19"]
        elif width == 4:
            terms = ["x", "y"] * 2
        samples = [str({"x": 19, "y": MAX}.get(t, t)) for t in terms]
        emit = " ".join(f"push signal {t};" for t in terms)
        # Passing each word by value costs one local operation.
        formals = ", word x, word y" if width > 1 else ""
        actuals = f", 19, {MAX}" if width > 1 else ""
        proc.write_text(f"""
          proc frame(quota(Ticks) ticks, array signal{formals})
              returns (quota(Ticks) ticks, (array | array) signal)
              ensures ticks.balance == ticks.balance - 1
              ensures signal.left when ticks.balance >= 1
              ensures signal.right when ticks.balance <= 0
              ensures signal.left.contents == signal.contents ++ [{','.join(terms)}]
              ensures signal.left.length == signal.length + {width}
              ensures signal.right.contents == signal.contents
              ensures signal.right.length == signal.length {{
            if split ticks 1 as ticket {{
              spend ticket; {emit} left signal array;
            }} else {{ right signal array; }}
          }}
        """)
        invoke("check", proc)
        runs = {0, 1, 2, 64//width, 64//width + 1, 100, 257, 1100, 4096//width}
        for n in sorted(runs):
            if n*width > 4096:
                continue
            tail = [[], samples[:-1], ["11", "23"]][n % 3][:4096 - n*width]
            words = samples*n + tail
            end = " ".join(f"push out {x};" for x in tail)
            client.write_text(f"""
                use "frame.lorlib";
                pool with (quota(Ticks) ticks = {n}) {{
                  array out;
                  repeat {n} {{
                    call frame(ticks, out{actuals});
                    match out {{ left {{}} right {{}} }}
                  }}
                  {end} drop out;
                }}
            """)
            csv = ",".join(words) or "-"
            cost = ["--allow", f"Ticks={n}", "--spends", f"Ticks={n}"]
            invoke("portable", client, *cost, "--suffix", csv)
            invoke("verify", client, 1000000, 20000, 1, *cost, "--drops", csv)
            counts["clients"] += 1
            counts["long"] += len(words) > 64
            counts["at limit"] += len(words) == 4096
            wrong = [samples*(n-1) + tail if n else samples]
            if words:
                changed = words.copy()
                i = len(changed)//2
                changed[i] = str(int(changed[i]) ^ 1)
                wrong.append(changed)
            for values in wrong:
                bad = ",".join(values) or "-"
                invoke("portable", client, *cost, "--suffix", bad, reject="cannot prove suffix=")
                invoke("verify", client, 1000000, 20000, 1, *cost, "--suffix", bad,
                       reject="expected suffix=")
                counts["mutations"] += 1
    print("Sample frames", dict(counts))


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        varied(Path(tmp))
        lengths(Path(tmp))
        frames(Path(tmp))
