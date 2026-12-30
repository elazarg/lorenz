"""Exercise byte and little-endian word files against the host and reference CLI."""
from pathlib import Path
from struct import pack
from tempfile import TemporaryDirectory

from plugin_meter import MASK
from plugin_readers import compile_checked, node
from plugins import EX, NODE, expect, invoke

HIST = EX / "histogram.lor"
ZIP = EX / "interleave-lengths.lor"


def words(xs):
    return pack(f"<{len(xs)}I", *xs)


def histogram(tmp):
    wasm = tmp / "hist.wasm"
    compile_checked(HIST, wasm, 1, limit=8192)
    path = tmp / "keys.u32le"
    dst = tmp / "counts.u32le"
    for xs in ([], [2, 0, 2, 9], [0, 1 << 31, 2, MASK, 1 << 30], [0]*8192):
        n = len(xs)
        path.write_bytes(words(xs))
        out = [0]*n
        for k in xs:
            if k < n:
                out[k] += 1
        budget = [13*n + 10, 2*n, 1, 1]
        request = ["--u32le", path, *budget]
        text = invoke("trace", HIST, "--wasm", wasm, *request)
        csv = ",".join(map(str, xs)) or "-"
        assert text == invoke("trace", HIST, "--wasm", wasm, csv, *budget)
        expect("sent=[" + ",".join(map(str, out)) + "]", text)
        if NODE:
            output = ["--write-u32le", dst, "--certify", HIST, "--pages", 1]
            result = node(wasm, *request, *output)
            assert result == dict(status=4, sent=out, spent=1, remaining=0)
            assert dst.read_bytes() == words(out)
            # A failed publication still spends one call. It cannot overwrite an old result.
            dst.write_bytes(b"existing")
            assert node(wasm, *request, *output) == dict(result, status=3)
            assert dst.read_bytes() == b"existing"
            dst.unlink()
            if n > 255:
                assert node(wasm, *request, "--write", dst) == dict(result, status=3)
                assert not dst.exists()

    # Metadata alone is enough to reject a partial word or deny a large input.
    args = ["--u32le", path, MASK, MASK, 1, 1]
    for length in (1, 2, 3, 5, 11):
        path.write_bytes(b"x"*length)
        expect("multiple of 4", invoke("run", HIST, *args, reject=True))
        if NODE:
            expect("multiple of 4", node(wasm, *args, reject=True))
    with path.open("wb") as handle:
        handle.truncate(4*MASK)
        expect("status=0", invoke("trace", HIST, *args))
        if NODE:
            result = node(wasm, *args, "--write-u32le", dst)
            assert result == dict(status=0, sent=None, spent=0, remaining=1)
            assert not dst.exists()
        handle.truncate(4*(MASK+1))
        expect("length must fit in 32 bits", invoke("run", HIST, *args, reject=True))
        if NODE:
            node(wasm, *args, reject=True)


def interleave(tmp):
    wasm = tmp / "zip.wasm"
    compile_checked(ZIP, wasm, 2, limit=4096)
    a, b, out = tmp / "a", tmp / "b", tmp / "out"
    samples = [0x12345678, 0x80000000, MASK]
    for mode_a, mode_b in (("u32le", "bytes"), ("bytes", "u32le"), ("u32le", "u32le")):
        left = samples if mode_a == "u32le" else [4, 0, 255]
        right = samples[:2] if mode_b == "u32le" else [0, 255]
        a.write_bytes(words(left) if mode_a == "u32le" else bytes(left))
        b.write_bytes(words(right) if mode_b == "u32le" else bytes(right))
        xs = [x for pair in zip(left, right) for x in pair]
        files = ["--" + mode_a, a, "--reader-" + mode_b, b]
        budget = [19, 9, 1, 1]
        csv = [",".join(map(str, left)), "--reader", ",".join(map(str, right))]
        assert invoke("trace", ZIP, *files, *budget) == invoke("trace", ZIP, *csv, *budget)
        expect("status=0", invoke("run", ZIP, *files, 19, 8, 1, 1))
        if NODE:
            save = ["--write-u32le", out, "--certify", ZIP]
            denied = node(wasm, *files, 19, 8, 1, 1, *save)
            assert denied["status"] == 0 and not out.exists()
            assert node(wasm, *files, *budget, *save) == dict(status=4, sent=xs, spent=1, remaining=0)
            assert out.read_bytes() == words(xs)
            out.unlink()
    for invalid in (["--u32le", a, "--reader", "1"], ["1", "--reader-u32le", b]):
        invoke("run", ZIP, *invalid, *budget, reject=True)
        if NODE:
            node(wasm, *invalid, *budget, reject=True)


def chunks(tmp):
    # More than two 64 KiB transfers in each direction. Word order is
    # observable even if each individual chunk was decoded correctly.
    wasm = tmp / "copy.wasm"
    src = tmp / "copy.lor"
    src.write_text("""stream copy(mut array dst, array keys) steps infer {
  for x in keys { emit dst x; }
}
plugin copy upto 32769 accept 1 publish with quota(Calls);
""")
    invoke("compile", src, wasm)
    raw = tmp / "words"
    out = tmp / "copy"
    xs = [(0x01020304 + i * 0x00100001) & MASK for i in range(32769)]
    raw.write_bytes(words(xs))
    args = ["--u32le", raw, 3*len(xs)+7, 2*len(xs), 1, 1]
    text = invoke("trace", src, "--wasm", wasm, *args)
    expect("sent=[" + ",".join(map(str, xs)) + "]", text)
    if NODE:
        result = node(wasm, *args, "--write-u32le", out, "--certify", src)
        assert result["status"] == 4 and result["sent"] == xs
        assert out.read_bytes() == raw.read_bytes()


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        histogram(Path(folder))
        interleave(Path(folder))
        chunks(Path(folder))
    print("Checked binary inputs, mixed reader widths, denied staging and word publication")
