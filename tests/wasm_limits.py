"""Boundary tests for the word and pool compilers. Run after lake build lorenz."""

from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from wasm import MAX, NODE, WABT, call, compile_pool, engine, price, reference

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
    word(root, "x", kernel(GET + b"\0" + SET + b"\0" + GET + b"\0", stores=1),
         "next fresh local")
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

    # Sharing keeps code small. Substitution expands an expression to
    # 4,095 nodes after eleven doublings. Append one or two unary nodes.
    def double(extra):
        dead = b"".join((GET + leb(i)) * 2 + b"\x6a" + SET + leb(i+1) for i in range(11))
        test = GET + leb(11) + b"\x45" * extra + SET + leb(12)
        return kernel(dead + test + GET + b"\x00", stores=12)

    word(root, "x", double(1))
    word(root, "x", double(2), failure)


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
        receipts(root)
        staging(root)
        refusals(root)
    print("Checked WebAssembly decoding, symbolic work, staging and refusal boundaries")
