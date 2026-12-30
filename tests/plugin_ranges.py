"""Compare range guards while keeping source prices and unsigned arithmetic fixed."""
from pathlib import Path
from tempfile import TemporaryDirectory

from source import expect, invoke


def library(row, guard):
    return f"""export available;
stream available(mut array out, array samples {{id,stock,held}}) returns word
  budget steps 64*rows(n,3) + 16 width rows(n,3) {{
  let ok = 1;
  for {row} in samples {{
    if {guard} {{ set ok = 0; break; }}
    emit out {row}.stock - {row}.held;
  }}
  return ok;
}}
"""


def separate(limit):
    return library("q", f"(q.id == 0) | (q.id > {limit}) | (q.stock > {limit}) | (q.held > q.stock)")


def combined(limit):
    # Both the order of the tests and the orientation of each comparison change.
    return library("v", f"(v.stock < v.held) | ({limit} < (v.held | (v.stock | v.id))) | (0 == v.id)")


def check(tmp):
    client, old, new = (tmp / name for name in ("client.lor", "old.lorlib", "new.lorlib"))
    client.write_text('use "old.lorlib"; plugin available(samples) upto 96 publish with quota(Calls);')
    for mask in (0, 1, 7, 255, 65535, 2**31 - 1, 2**32 - 1):
        old.write_text(separate(mask))
        new.write_text(combined(mask))
        expect("identical admission gates and offers", invoke("relink", client, old, new, "--same"))

    old.write_text(combined(65535))
    new.write_text(separate(65535))
    flags = ("--replace", old, new, "--same")
    wasm = tmp / "available.wasm"
    assert invoke("compile", client, wasm, *flags) == invoke("certify", client, wasm, *flags)
    for words, sent in (("1,65535,0,2,8,5", "[65535,3]"), ("1,8,5,1,0,1", "none")):
        result = invoke("trace", client, "--wasm", wasm, words, 1000, 10, 1, 1, *flags)
        expect("sent=" + sent, result)

    # Each refused proof has an actual witness. Include a non-mask, a missing
    # range, an unchecked subtraction and a dropped rejection of key zero.
    full = combined(65535)
    for limit, edited, witness in (
        (6, combined(6), "2,5,0"),
        (65535, full.replace("(v.stock | v.id)", "v.id"), "1,65536,0"),
        (65535, full.replace("(v.stock < v.held) | ", ""), "1,0,1"),
        (65535, full.replace(" | (0 == v.id)", ""), "0,8,5"),
    ):
        old.write_text(separate(limit))
        new.write_text(edited)
        expect("identical admission gates", invoke("relink", client, old, new))
        expect("cannot prove matching", invoke("relink", client, old, new, "--same", reject=True))
        args = ("run", client, witness, 1000, 10, 1, 1)
        assert invoke(*args) != invoke(*args, "--replace", old, new)


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        check(Path(directory))
    print("Checked reordered field guards, range masks and changed deliveries")
