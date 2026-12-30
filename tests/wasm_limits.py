"""Boundary tests for the word and pool compilers. Run after lake build lorenz."""

import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from wasm import MAX, NODE, WABT, call, compile_pool, engine, price, reference

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from experiments.compiler.machine import Machine, decode_receipt

GET = b"\x20"
SET = b"\x21"
CONST = b"\x41"
ZERO = CONST + b"\x00"
RETURN = b"\x0f\x0b"


def leb(n):
    """Unsigned LEB for the indices and lengths in the fixtures."""
    result = bytearray()
    while n >= 128:
        result.append(128 | (n & 127))
        n >>= 7
    result.append(n)
    return bytes(result)


def size(data):
    return leb(len(data)) + data


def kernel(code, *, arity=1, stores=0, end=RETURN, image=None):
    """Build a one-function module. Keep immediate bytes under test explicit."""
    signature = b"\x01\x60" + leb(arity) + b"\x7f" * arity + b"\x01\x7f"
    slots = b"\x01" + leb(stores) + b"\x7f" if stores else b"\x00"
    body = slots + code + end
    run = b"\x03run\x00\x00"
    if image is None:
        exports = b"\x07" + size(b"\x01" + run)
        data = b""
    else:
        memory = b"\x05\x04\x01\x01\x01\x01"
        exports = memory + b"\x07" + size(b"\x02" + run + b"\x06memory\x02\x00")
        data = b"\x0b" + size(b"\x01\x00" + ZERO + b"\x0b" + size(image))
    return (b"\x00asm\x01\x00\x00\x00\x01" + size(signature)
            + b"\x03\x02\x01\x00" + exports + b"\x0a" + size(b"\x01" + size(body)) + data)


def word(root, source, module, error=None, *, arity=1):
    src = root / "word.lorlib"
    params = ", ".join(["word x", *(f"word x{i}" for i in range(1, arity))])
    src.write_text(f"fn test({params}) returns word steps infer {{ return {source}; }}")
    path = root / "test.wasm"
    path.write_bytes(module)
    report = call("certify", src, path, "--word", "test", error=error)
    if error is None:
        if WABT:
            subprocess.run([WABT, path], check=True, timeout=10)
        bill = price(report)
        assert bill["bytes"] == len(module)
        return bill


def locals_and_depth(root):
    # The last legal slot includes the parameter in the 4,096 total.
    def chain(n):
        code = b"".join(GET + leb(i) + SET + leb(i+1) for i in range(n))
        return kernel(code + GET + leb(n), stores=n)

    bill = word(root, "x", chain(4095))
    assert bill["locals"] == 4096 and bill["ops"] == 8192
    word(root, "x", chain(4096), "local limit")
    word(root, "x", kernel(GET + leb(1)), "outside initialized locals")
    # A parameter is already initialized. Replacing it does not initialize
    # any of the explicitly declared extra slots.
    put = GET + leb(0) + SET + leb(0)
    read = GET + leb(0)
    word(root, "x", kernel(put + read, stores=1), "early return")
    word(root, "x", kernel(read + SET + leb(2) + read, stores=2), "next fresh local")
    word(root, "x", kernel(read + put + read), "store must consume the entire stack")
    word(root, "x", kernel(read + b"\x04\x7f" + put + read + b"\x05" + ZERO + b"\x0b"),
         "local.set inside a conditional")
    bill = word(root, "x", kernel(put * 4096 + read))
    assert bill["locals"] == 1 and bill["ops"] == 8194
    word(root, "x", kernel(put * 4097 + read), "assignment limit")
    # A stale read after an overwrite would wrongly certify the identity.
    word(root, "x", kernel(ZERO + SET + leb(0) + read), "cannot prove")
    word(root, "x", kernel(read + SET + leb(1) + ZERO + SET + leb(0) + GET + leb(1), stores=1))
    word(root, "x63", kernel(GET + leb(63), arity=64), arity=64)
    word(root, "x", kernel(GET + b"\0", arity=65), "too many parameters")

    # A valid dead assignment is still evaluated, analyzed and charged.
    def unused(expr):
        return kernel(expr + SET + b"\x01" + GET + b"\x00", stores=1)

    bill = word(root, "x", unused(ZERO + b"\x45" * 511))
    assert bill["stack"] == 1 and bill["ops"] == 515
    word(root, "x", unused(ZERO + b"\x45" * 512), "expression depth exceeds")
    begin = CONST + b"\x01\x04\x7f"
    close = b"\x05" + ZERO + b"\x0b"
    bill = word(root, "x", unused(begin * 511 + ZERO + close * 511))
    assert bill["control"] == 511
    word(root, "x", unused(begin * 513 + ZERO + close * 513), "excessive block nesting")


def code_limit(root):
    # Fixed-width padded constants are allowed by WebAssembly. A sequence
    # of shallow independent expressions reaches the byte limit before
    # any local, expression depth, instruction count or reification limit.
    zero = CONST + b"\x80\x80\x80\x80\x00"
    tree = zero + (zero + b"\x6a") * 8
    count = 4034
    assignments = b"".join(tree + SET + leb(i) for i in range(1, count+1))
    body = assignments + GET + b"\0"
    padding = 256 * 1024 - (2 + len(leb(count)) + len(body) + len(RETURN))
    assert 0 < padding < 100

    def sized(extra):
        code = tree + b"\x45" * (padding + extra) + body[len(tree):]
        return kernel(code, stores=count)

    bill = word(root, "x", sized(0))
    assert bill["ops"] == 18 * count + padding + 2
    word(root, "x", sized(1), "code size exceeds checker limit")


def immediates(root):
    for encoded, value in [
        ("40", -64), ("3f", 63), ("bf 7f", -65), ("c0 00", 64),
        ("ff ff ff ff 07", 2**31 - 1), ("80 80 80 80 78", -(2**31)),
        ("ff ff ff ff 7f", -1), ("80 80 80 80 00", 0),
    ]:
        bill = word(root, value & MAX, kernel(CONST + bytes.fromhex(encoded)))
        assert bill["ops"] == 2
    for encoded in ("80 80 80 80 08", "ff ff ff ff 77"):
        word(root, 0, kernel(CONST + bytes.fromhex(encoded)), "signed LEB32 overflow")
    word(root, "x", kernel(GET + leb(2**32)), "unsigned LEB32 overflow")
    word(root, "x", kernel(GET + leb(MAX)), "outside initialized locals")
    for op in [GET, CONST]:
        word(root, 0, kernel(op + b"\x80" * 4, end=b""), "unexpected end")
        word(root, 0, kernel(op + b"\x80" * 5 + b"\x00"), "overlong LEB32")


def reconstruction(root):
    # A chain of n nodes charges 1 + ... + n for reconstruction. Fill
    # the entire budget with dead assignments and a final local.get.
    depths = [512]*7 + [507, 31, 2, 1, 1]
    assert sum(n*(n+1)//2 for n in depths) + 1 == 2**20

    def repeated(sizes):
        dead = b"".join(ZERO + b"\x45" * (n-1) + SET + leb(i)
                        for i, n in enumerate(sizes, 1))
        return kernel(dead + GET + b"\x00", stores=len(sizes))

    failure = "inconclusive: unsafe, unsupported or oversized word computation"
    word(root, "x", repeated(depths))
    word(root, "x", repeated(depths + [1]), failure)

    # Once substitution exceeds the formula limit, the independent
    # binding proof should still work and charge the dead instructions.
    def double(extra):
        dead = b"".join((GET + leb(i)) * 2 + b"\x6a" + SET + leb(i+1) for i in range(11))
        test = GET + leb(11) + b"\x45" * extra + SET + leb(12)
        return kernel(dead + test + GET + b"\x00", stores=12)

    assert word(root, "x", double(1))["ops"] == 49
    assert word(root, "x", double(2))["ops"] == 50

    # A single expression still has a hard 4,096-node limit.
    tree = ZERO
    for _ in range(11):
        tree = tree * 2 + b"\x6a"
    dead = SET + leb(1) + GET + leb(0)
    word(root, "x", kernel(tree + b"\x45" + dead, stores=1))
    word(root, "x", kernel(tree + ZERO + b"\x6a" + dead, stores=1), failure)


def stopping(root):
    """A zero test can be redundant on one recurrence and essential on another."""
    digits = Path("examples/words.lor")
    for name, ops, slots in (("score", 80, 9), ("pairScore", 160, 10)):
        report = call("target", digits, "--word", name, "--ops", ops,
                      "--control", 1, "--locals", slots)
        assert price(report)["ops"] <= ops
        # Retain a legal alternative with less stack, even if its run takes longer.
        call("target", digits, "--word", name, "--stack", 2, "--ops", 3*ops//2 + 2,
             "--locals", 4, "--control", 1)

    stopped = root / "stopped.lorlib"
    continued = root / "continued.lorlib"
    args = ("--word", "sum")
    for surcharge in (False, True):
        stop = "if n == 0 { break; }"
        step = "r + n % 10" + (" + 1" if surcharge else "")
        source = f"""fn sum(word x) returns word steps infer {{
          let n = x; let r = 0;
          repeat 6 {{ {stop} set r = {step}; set n = n / 10; }}
          return r;
        }}"""
        stopped.write_text(source)
        continued.write_text(source.replace(stop, ""))
        original = root / f"stopped-{surcharge}.wasm"
        eager = root / f"continued-{surcharge}.wasm"
        call("compile", continued, eager, *args)
        call("compile", stopped, original, *args)
        if surcharge:
            call("certify", stopped, eager, *args, error="cannot prove")
        else:
            call("certify", stopped, eager, *args)
            call("target", stopped, *args, "--ops", 42, "--control", 0, "--result", 54)
        if NODE:
            xs = [(x,) for x in (0, 1, 10, 1000, 100000, 1000000, MAX)]
            expected = [sum(map(int, str(x)[-6:])) for x, in xs]
            actual = [v + surcharge * min(6, len(str(x)) if x else 0)
                      for v, (x,) in zip(expected, xs)]
            assert engine(original, xs) == list(map(str, actual))
            assert engine(eager, xs) == [str(v + 6*surcharge) for v in expected]


def sharing(root):
    src = root / "grow.lorlib"
    args = ["--word", "grow"]
    raw = root / "independent.wasm"
    samples = [(x,) for x in (0, 1, 2, 3, 31, 83, 1 << 31, MAX - 1, MAX)]

    def source(n, expr="y + y", claim=""):
        return f"""fn grow(word x) returns word steps infer {claim} {{
  let y = x;
  repeat {n} {{ set y = {expr}; }}
  return y;
}}
"""

    def chain(n, op, mutate=False):
        # Encode n-1 fresh assignments and a final expression independently.
        code = b"".join((GET + leb(i)) * 2 + op + SET + leb(i+1) for i in range(n-1))
        last = GET + leb(n-1) + GET + leb(0 if mutate else n-1) + op
        return kernel(code + last, stores=n-1)

    for n in (11, 12, 31, 32, 128):
        src.write_text(source(n) + "comptime out = grow(83);")
        assert f"@out={83 << n & MAX} " in call("comptime", src)
        raw.write_bytes(chain(n, b"\x6a"))
        bill = price(call("certify", src, raw, *args))
        assert bill == dict(ops=4*n, locals=n, stack=2, bytes=raw.stat().st_size,
                            control=0, pages=0)
        if WABT:
            subprocess.run([WABT, raw], check=True, timeout=10)
        results = [str(x << n & MAX) for x, in samples]
        if NODE:
            assert engine(raw, samples) == results
        if n >= 12:
            assert price(call("target", src, *args, "--baseline")) == bill
            call("certify", src, raw, *args, "--ops", 4*n-1, error="no validated candidate")
            call("certify", src, raw, *args, "--locals", n-1, error="no validated candidate")
            optimized = root / f"optimized-{n}.wasm"
            ops = 4 if n < 32 else 2
            report = call("compile", src, optimized, *args, "--ops", ops, "--suggest")
            assert price(report)["ops"] == ops and price(report)["locals"] == 1
            expected = f"(x * {1 << n})" if n < 32 else "0"
            assert f"ensures result == {expected}" in report
            if n >= 32:
                assert "result<=0 " in call("certify", src, optimized, *args, "--result", 0)
            if NODE:
                assert engine(optimized, samples) == results
        # Reading the input instead of the previous slot changes the value
        # even when every correct answer is zero modulo 2^32.
        raw.write_bytes(chain(n, b"\x6a", mutate=True))
        if NODE:
            assert engine(raw, [(1,)]) != [str(1 << n & MAX)]
        call("certify", src, raw, *args, error="cannot prove")

    # Neither a coefficient nor a small tree describes repeated squaring.
    src.write_text(source(128, "y * y"))
    raw.write_bytes(chain(128, b"\x6c"))
    compiled = root / "square.wasm"
    bill = price(call("certify", src, raw, *args))
    assert bill == price(call("target", src, *args, "--baseline"))
    assert bill["ops"] == 512 and bill["locals"] == 128
    call("target", src, *args, "--baseline", "--locals", 1, error="no validated candidate")
    compact = price(call("compile", src, compiled, *args, "--locals", 1))
    sq = (GET + leb(0)) * 2 + b"\x6c"
    assert compiled.read_bytes() == kernel((sq + SET + leb(0)) * 127 + sq)
    assert compact == dict(ops=512, locals=1, stack=2, bytes=932, control=0, pages=0)
    assert price(call("certify", src, compiled, *args)) == compact
    raw.write_bytes(kernel((sq + SET + leb(0)) * 127 + sq[:-1] + b"\x6a"))
    call("certify", src, raw, *args, error="cannot prove")
    if NODE:
        assert engine(compiled, samples) == [str(pow(x, 2**128, 2**32)) for x, in samples]
    raw.write_bytes(chain(128, b"\x6c", mutate=True))
    call("certify", src, raw, *args, error="cannot prove")
    # Computing a dead assignment may trap. Its safety proof is mandatory.
    raw.write_bytes(kernel(ZERO + ZERO + b"\x6e" + SET + leb(1) + ZERO, stores=1))
    src.write_text(source(128))
    call("certify", src, raw, *args, error="unsafe")
    raw.write_bytes(kernel(ZERO + ZERO + b"\x6e" + SET + leb(0) + ZERO))
    call("certify", src, raw, *args, error="unsafe")
    # The denominator can also be proved safe by substituting a prior slot.
    for d in (0, 1):
        raw.write_bytes(kernel(CONST + leb(d) + SET + leb(1) +
                               ZERO + GET + leb(1) + b"\x6e", stores=1))
        call("certify", src, raw, *args, error=None if d else "unsafe")

    # Contract extraction can see published results only.
    src.write_text(source(12, claim="ensures result == x << 12"))
    call("check", src)
    src.write_text(source(12, claim="ensures result == x << 13"))
    call("check", src, error="exact result unproved")
    src.write_text(source(128, claim="ensures result <= 0"))
    call("check", src)
    src.write_text(source(31, claim="ensures result <= 0"))
    call("check", src, error="result bound")
    caller = "fn useGrow(word x) returns word steps infer { return grow(x) + 1; }"
    src.write_text(source(128) + caller)
    call("target", src, "--word", "useGrow", "--ops", 2, "--result", 1)
    call("target", src, "--word", "useGrow", "--suggest", error="public callee")
    src.write_text(source(128, claim="ensures result == 0") + caller)
    assert "ensures result == 1" in call("target", src, "--word", "useGrow", "--suggest")

    src.write_text(source(128, "y + y + 1"))
    assert "ensures result == 4294967295" in call("target", src, *args, "--suggest")
    src.write_text(source(128, "min(y, y)"))
    call("target", src, *args, "--baseline")
    assert "ensures result == x" in call("target", src, *args, "--ops", 2, "--suggest")

    # The two branches each write a fresh slot before computing a result.
    src.write_text("""fn grow(word x, word z) returns word steps infer {
  let y = x;
  let t = y;
  repeat 128 { set t = y; set y = y * t + z; }
  if x == 42 { set y = y + 5; set y = y + z; }
  else { set y = y + 6; set y = y * z; }
  return y;
}""")
    arms = root / "arms.wasm"
    # Both original arguments stay live through the loop and branches.
    branches = price(call("compile", src, arms, *args))
    assert 3 <= branches["locals"] < 10, branches
    if NODE:
        pairs = [(x, z) for x in (0, 42, 43, MAX) for z in (0, 1, 13, MAX)]
        expected = []
        for x, z in pairs:
            y = x
            for _ in range(128):
                y = (y * y + z) & MAX
            expected.append(str((y + 5 + z if x == 42 else (y + 6)*z) & MAX))
        assert engine(arms, pairs) == expected

    # Turning one loop into exponentially many distinct paths must stop.
    branch = "if x == 0 { set y = y + y; } else { set y = y * y; }"
    src.write_text(source(128).replace("set y = y + y;", branch))
    missing = root / "paths.wasm"
    call("compile", src, missing, *args, error="symbolic fragment or budget")
    assert not missing.exists()


def receipts(root):
    src = root / "empty.lor"
    src.write_text("pool {}")
    out = root / "empty.wasm"

    def candidate(record, error=None):
        out.write_bytes(kernel(CONST + b"\x04", arity=3, image=b"VR\x01\x00" + record))
        call("certify", src, out, error=error)

    # Zero charge, empty history. The size guard applies to an encoded
    # amount, even when a long string of continuation bytes adds no value.
    candidate(b"\x80" * 31 + bytes(7))
    candidate(b"\x80" * 32 + bytes(7), "receipt amount exceeds 224 bits")
    candidate(bytes(6) + b"\x80" * 31 + b"\x01", "truncated sequence")
    candidate(bytes(6), "unexpected end")


def publications(root):
    """Both hosts must keep all releases and select only public buffers."""
    path = root / "releases.wasm"
    args = (130, 9, 2)
    cap = (1 << 40) + 7
    header = b"VR\x01\x00" + leb(130) + leb(256) + bytes([9, 3, 2, 0])
    js = """
    import {readFileSync} from 'node:fs';
    import {load, format} from './tools/run.mjs';
    const receipt = load(readFileSync(process.argv[1]))(130, 9, 2);
    if (receipt.published && typeof receipt.published[0].capacity !== 'bigint')
      throw new Error('publication lost precision');
    console.log(JSON.stringify([receipt, format(receipt)],
      (_, n) => typeof n === 'bigint' ? Number(n) : n));
    """
    for tag, kind in [(1, "drop"), (4, "publish")]:
        image = (header + bytes([6, 1, 2, 1, 5, tag]) + leb(cap) + bytes([2, 0]) + leb(MAX)
                 + bytes([3, 1, 12, 0, 1]) + leb(ord("α")) + bytes([2, 5, 2, tag, 0, 0, 2, 7]))
        path.write_bytes(kernel(CONST + b"\x04", arity=3, image=image))
        expected = dict(steps=dict(peak=130, net=128), cells=dict(peak=9, net=-2),
                        frames=dict(peak=2, net=0), trace=[
                            dict(kind="drop", capacity=2, words=[5]),
                            dict(kind=kind, capacity=cap, words=[0, MAX]),
                            dict(kind="refused", width=1, gap=3),
                            dict(kind="short", name="α", amount=5, gap=2),
                            dict(kind=kind, capacity=0, words=[]),
                            dict(kind="ready", width=7)])
        if tag == 4:
            expected["published"] = [dict(capacity=cap, words=[0, MAX]), dict(capacity=0, words=[])]
        assert decode_receipt(image, 0, args[1]) is None
        assert decode_receipt(image, 4, args[1]) == expected
        if shutil.which("wasm2wat"):
            assert Machine(path).receipt(args) == expected
        if NODE:
            result = subprocess.check_output([NODE, "--input-type=module", "-e", js, path],
                                             text=True, timeout=10)
            record, trace = json.loads(result)
            assert record == expected
            assert f"{kind} length=2 capacity={cap} words=[0,{MAX}]" in trace
            assert f"{kind} length=0 capacity=0 words=[]" in trace

    # The interpreter reads initialized data, so zero padding cannot hide truncation.
    invalid = [image[:i] for i in range(len(image))]
    for payload in [bytes([0, 1, 5]), bytes([1, 1]) + leb(MAX + 1),
                    bytes([1, 1]) + b"\x80" * 5 + b"\0"]:
        bad = header + bytes([1, 4]) + payload
        invalid.append(bad)
        if NODE:
            path.write_bytes(kernel(CONST + b"\x04", arity=3, image=bad))
            p = subprocess.run([NODE, "tools/run.mjs", path, *map(str, args)],
                               capture_output=True, timeout=10)
            assert p.returncode == 2 and p.stderr and not p.stdout
    for bad in invalid:
        try:
            decode_receipt(bad, 4, args[1])
        except ValueError:
            continue
        raise AssertionError("accepted malformed receipt")


def result_contract(root):
    """Publication is a consuming, pool-only operation with a distinct wire tag."""
    src = root / "results.lor"
    for code, reason in [
        ("proc leak() { repeat 0 { array a; publish a; } } pool {}", "only a pool may publish"),
        ("fn leak() { new; publish; } fn main() {}", "only main may publish"),
        ("pool { array a; publish a; drop a; }", "unknown or consumed"),
        ("pool { word w = 1; publish w; }", "expected array"),
        ("pool { array a; reserve a 1 { publish a; } else { drop a; } }", "type pending"),
        ("pool steps 1 cells 1 frames 0 publishes () delivers () {}", "found 'delivers'"),
    ]:
        src.write_text(code)
        call("check", src, error=reason)

    src.write_text("pool steps 2 cells 1 frames 0 publishes () { array a; drop a; }")
    call("portable", src, "--header", "--allow", "-")
    call("portable", src, "--published")
    call("portable", src, "--header", "--published", error="takes all limits")
    call("verify", src, 2, 1, 0, "--published", "-", error="expected published=[[]]")
    call("verify", src, 2, 1, 0, "--drops", "-")

    public = root / "public.lor"
    private = root / "private.lor"
    a, b = root / "public.wasm", root / "private.wasm"
    public.write_text("pool { array a; publish a; }")
    private.write_text("pool { array a; drop a; }")
    call("portable", public, "--header", error="requires a declared pool budget")
    assert compile_pool(public, a) == compile_pool(private, b)
    assert a.read_bytes() != b.read_bytes()
    call("certify", public, b, error="wrong admission, usage or events")
    call("certify", private, a, error="wrong admission, usage or events")
    diff = call("compare", public, private, 1, error="published=[[]]")
    assert "published=[]" in diff and diff.count("drops=[[]]") == 2
    assert "minimum cells=1" in call("require", public, 2, 0, "--published", "-")
    call("require", private, 2, 0, "--published", "-", error="published=[]")
    src.write_text("fn main() { new; publish; }")
    call("certify", src, a)
    call("portable", src, "--published", "-")


def publication_replay(root):
    """Replay actual dispatch, including denial and a cell-sensitive publication."""
    if not shutil.which("wasm2wat"):
        return
    src, out = root / "mixed.lor", root / "mixed.wasm"
    src.write_text("""
pool {
  array scratch; push scratch 5;
  array result; push result 42;
  reserve result 3 { cancel result; } else {}
  publish result;
  drop scratch;
  array tail; publish tail;
}
""")
    compile_pool(src, out)
    machine = Machine(out)
    assert machine.receipt((0, MAX, 0)) is None
    assert machine.receipt((MAX, 3, 0)) is None
    for cells in [4, 7, 8, MAX]:
        row = machine.receipt((MAX, cells, 0))
        status = (dict(kind="ready", width=3) if cells >= 8 else
                  dict(kind="refused", width=3, gap=8 - cells))
        first = dict(capacity=4 if cells >= 8 else 1, words=[42])
        last = dict(capacity=0, words=[])
        assert row["published"] == [first, last]
        assert row["trace"] == [status, dict(kind="publish", **first),
                                dict(kind="drop", capacity=1, words=[5]), dict(kind="publish", **last)]


def staging(root):
    src = root / "staged.lorlib"
    count = "9" * 20
    staged = f"""
fn echo(word x) returns word steps infer {{ repeat {count} {{ break; }} return x; }}
comptime out = echo(17);
"""
    src.write_text(staged)
    assert "@out=17 steps=6" in call("comptime", src)
    assert price(call("target", src, "--word", "echo", "--ops", count))["ops"] == 2
    call("target", src, "--word", "echo", "--ops", count+"9", error="exceeds 20 decimal digits")
    call("target", src, "--word", "echo", "--result", MAX+1, error="word must fit")
    src.write_text(staged.replace(count, count+"9"))
    call("comptime", src, error="expected a natural literal")
    src.write_text(staged.replace("break", "next"))
    call("comptime", src, error="inconclusive: comptime work exceeds")

    # A concrete call may still succeed beyond the symbolic unrolling
    # limit. The two meters must not be conflated.
    visits = """
fn inc(word x) returns word steps infer {
  let y = x;
  repeat 128 { set y = y + 1; }
  return y;
}
comptime out = inc(0);
"""
    src.write_text(visits)
    call("target", src, "--word", "inc")
    src.write_text(visits.replace("128", "129"))
    assert "@out=129 " in call("comptime", src)
    missing = root / "missing.wasm"
    call("compile", src, missing, "--word", "inc", error="symbolic fragment or budget")
    assert not missing.exists()

    src.write_text("comptime assert 1;\n" * 256)
    assert "comptime steps=256 " in call("comptime", src)
    src.write_text("comptime assert 1;\n" * 257)
    call("comptime", src, error=":257: too many declarations")


def refusals(root):
    src = root / "reserve.lor"
    staged = """
comptime width = 1 << 12;
pool { array a; reserve a @width { cancel a; } else {} drop a; }
"""
    src.write_text(staged)
    out = root / "reserve.wasm"
    compile_pool(src, out)
    cases = [(4100, cells, 0) for cells in (0, 1, 4096, 4097, MAX)] + [(4099, MAX, 0)]
    expected = [reference(src, args) for args in cases]
    assert expected[0] == expected[-1] == "denied"
    assert "short by 4096" in expected[1] and "short by 1" in expected[2]
    assert "capacity=4096" in expected[3] and expected[3] == expected[4]
    if NODE:
        assert engine(out, cases) == expected
    src.write_text(staged.replace("1 << 12", "4097"))
    call("target", src, error="reservation exceeds 4096")

    src.write_text("""
pool with (quota(Work) q = 0) {
  if split q 4294967295 as part { spend part; } else {}
}""")
    out = root / "quota.wasm"
    compile_pool(src, out, "--allow", "Work=0")
    args = (4, 1, 0)
    expected = reference(src, args)
    assert "short by 4294967295" in expected
    if NODE:
        assert engine(out, [args]) == [expected]


def sweeps(root):
    # Price one call per field, even when per-call optimization would
    # pick different code. Replay the actual bytes at both limits.
    src = Path("examples/compiler/batch-quote.lorlib")
    query = ["--word", "quote", "--sweep", "axis", 8]
    minimize = ["--min", "request-ops"]
    fast = root / "sweep.wasm"
    short = root / "small-quote.wasm"
    a = call("compile", src, short, *query)
    b = call("compile", src, fast, *query, *minimize)
    assert price(a)["ops"] == 126 and a.endswith("request_ops=830")
    assert price(b)["ops"] == 130 and b.endswith("request_ops=576")
    assert price(a)["bytes"] < price(b)["bytes"]
    for path, text, cost in [(short, a, 830), (fast, b, 576)]:
        replay = call("certify", src, path, *query, "--request-ops", cost)
        assert price(replay) == price(text) and replay.endswith(f"request_ops={cost}")
        call("certify", src, path, *query, "--request-ops", cost-1, error=f"ceiling of {cost}")
    both = call("target", src, *query, *minimize, "--candidate", short)
    assert both.splitlines()[0].endswith("request_ops=576")
    assert any(line.endswith("request_ops=830") for line in both.splitlines()[1:])
    assert "request_ops=576" in call("target", src, *query, "--request-ops", 576)
    call("target", src, *query, "--request-ops", 575, error="ceiling of 576")
    for cap, n, need in [("--stack", 4, 608), ("--ops", 126, 830), ("--control", 10, 830)]:
        cmd = ["target", src, *query, *minimize, cap, n]
        assert call(*cmd).splitlines()[0].endswith(f"request_ops={need}")
        call(*cmd, "--request-ops", need-1, error=f"ceiling of {need}")
    call("target", src, *query, "--ops", 1, error="no validated candidate")
    wrong = root / "wrong-sweep.wasm"
    wrong.write_bytes(b"not a module")
    call("target", src, *query, "--candidate", wrong, error="rejected")
    for flags, msg in [
        (["--sweep", "axis", 8], "requires --word"),
        (["--word", "quote", "--sweep", "missing", 8], "unknown sweep parameter"),
        (["--word", "quote", "--sweep", "axis"], "PARAM COUNT"),
        (["--word", "quote", "--sweep", "axis", 0], "between 1 and 256"),
        (["--word", "quote", "--sweep", "axis", 257], "between 1 and 256"),
        ([*query, "--sweep", "axis", 8], "duplicate"),
        ([*query, "--lengths", 4], "requires a plugin"),
        ([*query, "--request-ops", 800, "--request-ops", 600], "duplicate"),
        (["--word", "quote", "--request-ops", 660], "requires --lengths or --sweep"),
    ]:
        call("target", src, *flags, error=msg)

    # A variable shift takes two fewer operations at positions >=32.
    # Make the other argument change on every call. A host cannot
    # replace the fixed positions with arbitrary repeated indices.
    fields = Path("examples/compiler/fields.lorlib")
    for count in (1, 32, 33, 256):
        args = ["--word", "shiftWord", "--sweep", "position", count]
        bound = 8*min(count,32) + 6*max(count-32,0)
        path = root / f"shift-{count}.wasm"
        text = call("compile", fields, path, *args, *minimize, "--request-ops", bound)
        assert text.endswith(f"request_ops={bound}")
        call("certify", fields, path, *args, "--request-ops", bound-1, error=f"ceiling of {bound}")
        if shutil.which("wasm2wat"):
            machine = Machine(path)
            outputs, visits = zip(*(machine.run([MAX-i, i]) for i in range(count)))
            assert list(outputs) == [(MAX-i) >> i for i in range(count)]
            assert sum(v.ops for v in visits) == bound
    assert "result<=15" in call("target", fields, "--word", "lane", "--sweep", "header", 8,
                                "--result", 15, *minimize)
    # The feedback clause is universal even when every swept argument
    # happens to fit a tighter result range.
    call("target", fields, "--word", "lane", "--sweep", "header", 1, "--result", 0,
         *minimize, error="insufficient")


def files(root):
    src = root / "boundary.lor"
    text = b"pool {} //"
    src.write_bytes(text.ljust(65536, b"x"))
    call("target", src)
    src.write_bytes(text.ljust(65537, b"x"))
    call("target", src, error="exceeds 65536 bytes")
    src.write_bytes(text)

    sparse = root / "oversize.wasm"
    with sparse.open("wb") as output:
        output.truncate(16 * 1024 * 1024 + 1)
    call("certify", src, sparse, error="WebAssembly module too large")
    call("target", src, "--candidate", sparse, error="WebAssembly module too large")


if __name__ == "__main__":
    with TemporaryDirectory() as temp:
        root = Path(temp)
        files(root)
        immediates(root)
        locals_and_depth(root)
        code_limit(root)
        reconstruction(root)
        sharing(root)
        stopping(root)
        receipts(root)
        publications(root)
        result_contract(root)
        publication_replay(root)
        staging(root)
        sweeps(root)
        refusals(root)
    print("Checked WebAssembly decoding, symbolic work, staging and refusal boundaries")
