"""Check the operation and load counts of original, full-scan and early-exit guests."""
import argparse
from collections import Counter
from itertools import product
import json
from pathlib import Path
import random
import re
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
MAX = 2**32 - 1
LIMIT = {"readings":4096, "distinct":256}


def cases(name):
    if name == "readings":
        # All 14 examples of runs/first/own/haiku-2, then edge cases.
        for i, (xs, lo, hi) in enumerate((
            ([10,20,20,99],10,100), ([],10,100), ([10,20,15],10,100), ([9,20],10,100),
            ([10,101],10,100), ([10,100],10,100), ([50],50,50), ([50],60,40),
            ([],60,40), ([0],0,0), ([MAX],0,MAX), ([7,3],0,10),
            ([3,7,7,9],0,10), ([5]*4,5,5))):
            yield f"trial-{i}", xs, [lo,hi]
        good = list(range(10,4106))
        yield "valid", good, [10,5000]
        for i, where in ((0,"first"),(2048,"middle"),(4095,"last")):
            bad = good.copy()
            bad[i] = 0
            yield where, bad, [10,5000]
        yield "above", [MAX,0,0,0], [1,8]
        yield "descending", [2,1,5,5], [0,MAX]
        yield "oversize", [0]*4097, [0,MAX]
    else:
        yield "empty", [], []
        yield "mixed", [5,9,5,0,9], []
        yield "same", [17]*256, []
        yield "cycle8", list(range(8))*32, []
        yield "unique", list(range(256)), []
        yield "late", [MAX]*255 + [0], []
        yield "oversize", [0]*257, []
    for n in range(5):
        for i, xs in enumerate(product((0,1,2,MAX), repeat=n)):
            yield f"small-{n}-{i}", list(xs), [] if name == "distinct" else [1,2]
    rng = random.Random(905)
    for i in range(400):
        if name == "distinct":
            pool = [rng.choice([0,1,MAX,rng.getrandbits(32)]) for _ in range(rng.randint(1,12))]
            xs = rng.choices(pool, k=rng.randrange(32))
            args = []
        else:
            xs = sorted(rng.randrange(255) for _ in range(rng.randrange(37)))
            args = [0,254]
            if i % 3 == 0 and xs:
                xs[rng.randrange(len(xs))] = MAX
            elif i % 3 == 1:
                args = [7,247]
                if i % 2: rng.shuffle(xs)
        yield f"random-{i}", xs, args


def oracle(name, label, xs, args, variant):
    old = variant != 'early'
    n = len(xs)
    if name == "readings":
        steps = 30*n + 24
        lo, hi = args
        out = xs if xs == sorted(xs) and all(lo <= x <= hi for x in xs) else None
        i = next((j for j,x in enumerate(xs)
                  if not lo <= x <= hi or j > 0 and x < xs[j-1]), n)
        assert (i == n) == (out is not None)
        scratch = xs if old else xs[:i]
        reads = n if old or i == n else i + 1
        failed = sum((x < lo) + (x > hi) + (pos > 0 and x < xs[pos-1])
                     for pos,x in enumerate(xs))
        if variant == "controls":
            failed = sum(not prior <= x <= hi for x, prior in zip(xs,[lo]+xs))
            work = 11 + 13*n + 2*failed - 2*(i != n)
            ops = 47 + 33*n + 2*failed - 7*(i != n)
        elif old:
            work = 11 + 17*n + 2*failed - 2*(i != n)
            ops = 47 + 37*n + 2*failed - 7*(i != n)
        else:
            work = 11 + 13*n if i == n else 21 + 13*i
            ops = 47 + 33*n if i == n else 56 + 33*i
    else:
        steps = 15*n*n + 13*n + 9
        out = scratch = list(dict.fromkeys(xs))
        unique = len(out)
        pairs = sum(k*(k-1)//2 for k in Counter(xs).values())
        inner = sum(xs.index(x)+1 for x in xs)
        reads = n + (n*n if old else inner)
        if variant == "controls":
            work = 9 + 12*n + 3*n*n + 8*inner + 2*unique
            ops = 51 + 32*n + 16*n*n + 8*inner + 9*unique
        elif old:
            work = 9 + 11*n + 13*n*n + 2*unique + 2*pairs
            ops = 51 + 34*n + 26*n*n + 9*unique + 2*pairs
        else:
            work = 9 + 9*n + 9*inner + 2*unique
            ops = 51 + 20*n + 22*inner + 9*unique
    return dict(id=label, xs=xs, args=args, steps=steps, cells=2*n, out=out,
                scratch=scratch, reads=reads, work=work, ops=ops)


def command(*args, data=None):
    run = subprocess.run(args, input=data, text=True, capture_output=True, timeout=90)
    if run.returncode:
        raise RuntimeError(str(args[:3]) + "\n" + run.stdout + run.stderr)
    return run.stdout


def instrument(binary, dest):
    wat = command("wasm2wat", binary)
    def insert(m):
        raw = m[0]
        op = raw.split()[0].rstrip(")")
        if op in ("else", "end"): return raw
        names = ["ops"]
        if op == "i32.load": names.append("reads")
        if op == "i32.store": names.append("writes")
        return "".join(f"    global.get ${n} i32.const 1 i32.add global.set ${n}\n"
                       for n in names) + raw
    body = re.sub(r"^    +[a-z0-9._]+.*", insert, wat, flags=re.M).rstrip()[:-1]
    for n in ("ops", "reads", "writes"):
        body += f'\n  (global ${n} (export "{n}") (mut i32) (i32.const 0))'
    command("wat2wasm", "-", "-o", dest, data=body + ")")


def run(cli, tmp, name, variant):
    old = variant != "early"
    source = (HERE / variant if old else ROOT / "examples/plugins") / (name + ".lor")
    tests = [oracle(name, *r, variant) for r in cases(name)]
    binary = tmp / (variant + name + ".wasm")
    metered = tmp / (variant + name + ".meter.wasm")
    command(cli, "check", source)
    command(cli, "compile", source, binary, "--baseline")
    certificate = command(cli, "certify", source, binary)
    cap = int(re.search(r"\bops=(\d+)", certificate)[1])
    instrument(binary, metered)
    request = dict(binary=str(binary), metered=str(metered), cases=tests, limit=LIMIT[name])
    report = json.loads(command("node", HERE/"replay.mjs", data=json.dumps(request)))
    print(f"{name} {variant}: {len(tests)} inputs, {report['calls']} calls per guest, ops cap {cap}")
    for t in tests:
        n = len(t["xs"])
        if n > LIMIT[name]: continue
        actual = report["results"][t["id"]]
        assert actual <= cap
        assert t["ops"] == actual, (name, t["id"], t["ops"], actual)
        if t["id"].startswith(("small-", "random-")): continue
        price = command(cli, "price", source, str(n))
        assert f"steps<={t['steps']} cells<={t['cells']}" in price
        inp = ",".join(map(str,t["xs"])) or "-"
        trace = command(cli, "trace", source, "--wasm", binary, inp, str(t["steps"]), str(t["cells"]),
                        "1", "1", *map(str,t["args"]))
        info = {k:int(v) for k,v in re.findall(r"(status|spent|remaining|work|cells|ops)=(\d+)",trace)}
        valid = int(t["out"] is not None)
        assert info["status"] == (4 if valid else 1)
        assert info["spent"] == valid and info["remaining"] == 1-valid
        sent = re.search(r"sent=(none|\[.*?\])", trace)[1]
        assert (None if sent == "none" else json.loads(sent)) == t["out"]
        assert info["cells"] == n + len(t["scratch"])
        assert info["ops"] == actual
        assert info["work"] <= t["steps"]
        assert info["work"] == t["work"]
    for t in tests:
        if t["id"] in ("valid","first","middle","last","mixed","same","cycle8","unique","late"):
            print(f"  {t['id']:7} reads {t['reads']:6} work {t['work']:7} ops {t['ops']:8} "
                  f"cells {len(t['xs']) + len(t['scratch']):5}")

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("cli", type=Path, nargs="?", default=ROOT / ".lake/build/bin/lorenz")
    ns = ap.parse_args()
    with TemporaryDirectory() as tmp:
        for name in LIMIT:
            for variant in ("baseline", "controls", "early"):
                run(ns.cli.resolve(), Path(tmp), name, variant)
