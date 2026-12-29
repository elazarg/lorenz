"""The source checker must be able to replay every proposed clause offline."""
from pathlib import Path
from tempfile import TemporaryDirectory

from wasm import call, price

EXAMPLES = Path("examples/compiler")
AFFINE = EXAMPLES / "affine.lorlib"
ADOPTED = EXAMPLES / "feedback.lorlib"

# LLVM 21 output for cancelScale. The code returns seven, ignoring x.
FOLD = bytes.fromhex("0061736d01000000 01060160017f017f 03020100 0707010372756e0000 "
                     "0a0701050041070f0b")


def suggested(report):
    return "\n".join(s for s in report.splitlines() if s.startswith("ensures "))


def feedback(root):
    image = root / "fold.wasm"
    image.write_bytes(FOLD)
    source = root / "source.lorlib"
    replacement = root / "replacement.lorlib"
    args = ["--word", "cancelScale"]
    advice = suggested(call("certify", AFFINE, image, *args, "--suggest"))
    assert advice == "ensures result == 7\nensures result <= 7"
    assert suggested(call("target", AFFINE, *args, "--candidate", image, "--suggest")) == advice
    call("target", AFFINE, *args, "--suggest", "--suggest", error="duplicate")
    call("target", "examples/ingest.lor", "--suggest", error="requires --word")
    call("certify", AFFINE, image, "--word", "scaleEight", "--suggest", error="cannot prove")
    image.unlink()

    base = "fn cancelScale(word x) returns word steps infer "
    body = "{ return x * 3 + x * 5 - (x << 3) + 7; }"
    source.write_text(base + "ensures result <= 7 " + body)
    call("check", source, error="result bound")
    source.write_text(base + advice + " " + body)
    assert "steps=14 result<=7 result==7" in call("check", source)
    assert price(call("compile", source, image, *args, "--ops", 2))["ops"] == 2
    assert image.read_bytes() == FOLD
    call("target", source, *args, "--baseline", "--ops", 2, error="no validated")
    assert "steps=18 result<=8 result==8" in call("price", ADOPTED, "successor", 0)
    assert "steps=14" in call("price", ADOPTED, "cancelScale", 0)
    assert price(call("target", ADOPTED, *args))["ops"] == 2

    # A cheaper replacement can retain the stronger interface. Neither a
    # stale constant nor the stated range may justify its own proof.
    replacement.write_text(base + advice + " { return 7; }")
    call("check", replacement, "--against", source)
    for stale in [advice.replace("== 7", "== 6"), advice.replace("<= 7", "<= 6")]:
        replacement.write_text(base + stale + " " + body)
        call("check", replacement, error="result")
    replacement.write_text(base + advice + " " + body.replace("* 5", "* 4"))
    call("check", replacement, error="exact result unproved")

    # Relate two different exact formulas in a replacement check.
    f = "fn scale(word x) returns word budget steps 12 ensures result == "
    source.write_text(f + "(x << 3) { return x * 3 + x * 5; }")
    replacement.write_text(f + "(x * 8) { return x << 3; }")
    call("check", replacement, "--against", source)

    # Successful linked compilation does not authorize a public proof
    # that depends on an unpublished result of another helper.
    source.write_text("fn privateValue(word x) returns word steps infer { return 7; }\n"
                      + base + "{ return privateValue(x); }")
    call("target", source, *args)
    missing = root / "missing.wasm"
    call("compile", source, missing, *args, "--suggest", error="public callee")
    assert not missing.exists()
    source.write_text(source.read_text().replace("infer { return 7;", "infer ensures result == 7 { return 7;"))
    assert suggested(call("target", source, *args, "--suggest")) == advice


def dependencies(root):
    """Changing an unpublished implementation must preserve adopted formulas."""
    deps = ("fn secret(word x) returns word steps infer { return x * 3; }\n"
            "fn first(word x, word y) returns word steps infer ensures result == x { return x; }\n")
    head = "fn f(word x) returns word steps infer "
    cases = [
        ("x", "let d = secret(x); return x;", "let d = secret(x); return d;"),
        ("9", "let y = secret(x); set y = 9; return y;",
         "let y = secret(x); set y = y + 9; return y;"),
        ("3", "let y = 9; if secret(x) { set y = 3; } else { set y = 3; } return y;",
         "let y = 9; if secret(x) { set y = 3; } else { set y = 2; } return y;"),
        ("x", "let y = 9; if secret(x) { set y = 3; } return x;",
         "let y = 9; if secret(x) { set y = 3; } return y;"),
        ("x", "return select(secret(x), x, x);", "return select(secret(x), x, 0);"),
        ("x", "return first(x, secret(x));", "return first(secret(x), x);"),
        ("x", "if secret(x) { return x; } return x;",
         "if secret(x) { return x; } return 1;"),
        ("x", "let y = x; repeat 2 { if secret(x) { break; } set y = 4; } return x;",
         "let y = x; repeat 2 { if secret(x) { break; } set y = 4; } return y;"),
        ("x", "let y = x; repeat 2 { set y = secret(x); next; } return x;",
         "let y = x; repeat 2 { set y = secret(x); next; } return y;"),
        ("x", "return first(x, first(secret(x), secret(x)));",
         "return first(first(secret(x), x), 9);"),
    ]
    path, image = root / "demand.lorlib", root / "answer.wasm"
    flags = ["--word", "f", "--suggest"]
    for answer, unused, live in cases:
        path.write_text(deps + head + "{ " + unused + " }")
        advice = suggested(call("compile", path, image, *flags))
        assert advice.splitlines()[0] == "ensures result == " + answer, (unused, advice)
        changed = deps.replace("x * 3", "x + 1")
        path.write_text(changed + head + "{ " + unused + " }")
        assert suggested(call("certify", path, image, *flags)) == advice
        image.unlink()
        path.write_text(changed + head + advice + " { " + unused + " }")
        call("check", path)
        path.write_text(deps + head + "{ " + live + " }")
        call("target", path, *flags, error="public callee")
        path.write_text(deps + head + advice + " { " + live + " }")
        call("check", path, error="cannot establish exact result")

    # The eager source interpreter still pays for calls omitted from the target.
    path.write_text(deps + head + "{ " + cases[0][1] + " }\ncomptime kept = f(17);")
    assert "steps=8" in call("price", path, "f", 0)
    assert "@kept=17 steps=9" in call("comptime", path)
    assert price(call("target", path, *flags))["ops"] == 2

    # Even an unprojectable callee can be skipped for result extraction.
    # The compile-time fuel limit must still reject the concrete source call.
    path.write_text("fn busy(word x) returns word steps infer { repeat 65536 {} return x; }\n"
                    + head + "{ let d = busy(x); return x; }")
    call("target", path, "--word", "busy", error="symbolic fragment or budget")
    report = call("target", path, *flags)
    assert "lorenz_steps<=65544" in report and price(report)["ops"] == 2
    assert suggested(report) == "ensures result == x"
    path.write_text(path.read_text() + "\ncomptime answer = f(17);")
    call("check", path, error="comptime work exceeds 65536")


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        feedback(Path(tmp))
        dependencies(Path(tmp))
    print("Checked compiler feedback, offline source replay and public proof boundaries")
