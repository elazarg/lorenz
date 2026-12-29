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


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        feedback(Path(tmp))
    print("Checked compiler feedback, offline source replay and public proof boundaries")
