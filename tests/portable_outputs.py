"""Portable failures distinguish the complete release list from its known end."""
from pathlib import Path
from tempfile import TemporaryDirectory

from source import ROOT, expect, invoke


def releases(path):
    # The full history is exact with this provider. A conforming provider
    # may release a temporary before returning the unchanged buffer.
    source = """proc visit(array x) budget steps s + 4 cells 2*s + 2 frames 1 growth 0
  ensures x.contents == x.contents {}
pool steps 30 cells 10 frames 1 delivers ([17,23]) {
  array out; push out 17; push out 23; call visit(out); drop out;
}"""
    path.write_text(source)
    invoke("check", path)
    for args in [("--header",), ("--drops", "17,23")]:
        error = invoke("portable", path, *args, reject=True)
        expect("cannot prove drops=[[17,23]]", error)
        expect("known suffix=[[17,23]]", error)
        expect("a replacement procedure may drop private arrays", error)
        expect("--suffix 17,23", error)
        assert "--published" not in error
    invoke("portable", path, "--suffix", "17,23")
    tail = invoke("portable", path, "--suffix", 23, reject=True)
    expect("whole arrays", tail)
    assert "--suffix 17,23" not in tail

    # Only the pool can mark the public result. Changing the clause
    # alone leaves no publication, even in the original implementation.
    marked = source.replace("delivers", "publishes")
    path.write_text(marked)
    for args in [("check", path), ("portable", path, "--header")]:
        error = invoke(*args, reject=True)
        expect("published=[]", error)
        expect("publish a;", error)
        expect("drop a;", error)
    path.write_text(marked.replace("drop out;", "publish out;"))
    invoke("portable", path, "--header")
    invoke("portable", path, "--published", "17,23")

    # A call between publications can interrupt the audit suffix.
    receipts = ROOT / "examples/quotas/results.lor"
    error = invoke("portable", receipts, "--drops", 17, 23, reject=True)
    expect("--published 17 23", error)
    assert "--suffix" not in error
    invoke("portable", receipts, "--published", 17, 23)

    # The CLI spells one empty array as '-' and forbids an empty suffix.
    path.write_text(source.replace("push out 17; push out 23;", ""))
    expect("--suffix -", invoke("portable", path, "--drops", "-", reject=True))
    path.write_text("proc visit() {} pool { call visit(); }")
    error = invoke("portable", path, "--drops", reject=True)
    expect("list of releases or its contents unknown", error)
    assert "--suffix" not in error


def ambiguous(path):
    # A mutable loan loses content information without a procedure call.
    path.write_text("""fn touch(mut array x) steps infer {}
pool { array x; push x 9; call touch(x); publish x; array y; push y 4; publish y; }""")
    error = invoke("portable", path, "--published", 4, reject=True)
    expect("known final publications=[[4]]", error)
    expect("earlier publications or their contents are unknown", error)
    assert "private arrays" not in error and "--suffix" not in error

    path.write_text(path.read_text().replace("array y; push y 4; publish y;", ""))
    error = invoke("portable", path, "--published", reject=True)
    expect("list of publications or its contents unknown", error)
    assert "known suffix=[]" not in error and "private arrays" not in error

    # The first failing exit really does end with [1]. The other ends
    # with [2], so recommending --suffix 1 would be misleading.
    path.write_text("""proc pick(array x) returns ((array | array) x)
  ensures x.left.contents == x.contents
  ensures x.right.contents == x.contents { left x array; }
pool { array x; call pick(x); match x { left { push x 1; } right { push x 2; } } drop x; }""")
    error = invoke("portable", path, "--drops", 1, reject=True)
    expect("known suffix=[[1]]", error)
    assert "--suffix" not in error and "--published" not in error
    invoke("portable", path, "--suffix", 1, reject=True)


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        client = Path(tmp) / "results.lor"
        releases(client)
        ambiguous(client)
    print("portable output diagnostics passed")
