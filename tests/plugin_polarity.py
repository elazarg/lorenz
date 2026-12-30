"""Check private flag changes, including a reset inside a record scan."""
from pathlib import Path
from tempfile import TemporaryDirectory

from source import expect, invoke


def provider(negative):
    flag, start, stop, test = ("muted", 0, 1, "muted == 0") if negative else ("live", 1, 0, "live")
    return f"""export route;
fn stamp(word x) returns word steps infer {{ return x + 8; }}
stream route(mut array dst, array data {{channel,samples}}, array ignore, word minimum)
    returns word budget steps (96 + 16*len(ignore))*rows(len(data),2) + 32
    width rows(len(data),2) {{
  for event in data {{
    if event.samples >= minimum {{
      if event.channel == 0 {{ break; }}
      let {flag} = {start};
      for id in ignore {{
        if id == event.channel {{ set {flag} = {stop}; break; }}
      }}
      if {test} {{ emit dst stamp(event.channel); }}
    }}
  }}
  return 1;
}}
"""


def check(tmp):
    client, pre, post = (tmp / f for f in ("client.lor", "a.lorlib", "b.lorlib"))
    client.write_text('use "a.lorlib"; plugin route(data,ignore) upto (16,8) publish with quota(Calls);')
    a, b = provider(False), provider(True)
    args = ("relink", client, pre, post)
    swap = ("--replace", pre, post)
    pre.write_text(a)
    post.write_text(b)
    expect("identical admission gates and offers", invoke(*args, "--same"))
    for name, extra in [("first", ()), ("second", (*swap, "--same"))]:
        image = tmp / (name + ".wasm")
        assert invoke("compile", client, image, *extra) == invoke("certify", client, image, *extra)
        for samples, ignore, response in [
                ("-", "-", "status=4 sent=[] spent=1"),
                ("1,5", "-", "status=4 sent=[9] spent=1"),
                ("1,5,2,9,3,2,4,8", "1,7,4", "status=4 sent=[10] spent=1"),
                ("1,6,0,9,2,7", "-", "status=4 sent=[9] spent=1"),
                ("1,5,2", "3", "status=1 sent=none spent=0")]:
            request = (samples, "--reader", ignore, 10000, 64, 1, 1, 4)
            expect(response, invoke("trace", client, "--wasm", image, *request, *extra))

    # Repeated uses, both directions, and independently oriented flags.
    for alternate in ["0 == muted", "!muted"]:
        pre.write_text(b.replace("muted == 0", alternate))
        post.write_text(a)
        expect("identical admission gates and offers", invoke(*args, "--same"))
    pre.write_text(a.replace("if live {", "let off = 0; if live { if off == 0 { if live {")
                   .replace("stamp(event.channel); }", "stamp(event.channel); } } }"))
    post.write_text(b.replace("if muted == 0 {", "let on = 1; if muted == 0 { if on { if !muted {")
                    .replace("stamp(event.channel); }", "stamp(event.channel); } } }"))
    expect("identical admission gates and offers", invoke(*args, "--same"))

    # Each mutation fits the price and changes a concrete run.
    for left, right, blocked in [
            (a, b.replace("let muted = 0", "let muted = 1"), "-"),
            (a, b.replace("set muted = 1", "set muted = 0"), "1"),
            (a.replace("stamp(event.channel)", "live"), b.replace("stamp(event.channel)", "muted"), "-"),
            (a.replace("stamp(event.channel)", "stamp(live)"),
             b.replace("stamp(event.channel)", "stamp(muted)"), "-")]:
        pre.write_text(left)
        post.write_text(right)
        expect("identical admission gates", invoke(*args))
        expect("cannot prove matching", invoke(*args, "--same", reject=True))
        request = ("run", client, "1,5", "--reader", blocked, 10000, 64, 1, 1, 4)
        assert invoke(*request) != invoke(*request, *swap)


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        check(Path(folder))
    print("Checked private flag polarity, nested breaks, partial rows and leaky substitutions")
