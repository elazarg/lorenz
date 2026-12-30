"""A terminal discard can be invisible to an offer, never to an arbitrary stream caller."""
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

from plugin_same import AGREES, provider, strict
from plugins import MASK, NODE, engine, expect, invoke

BASE = """export stage;
stream stage(mut array dst, array input {key,value}, word valid) returns word
    budget steps 80*n + 16 width n {
  for row in input {
    emit dst row.key;
    emit dst row.value;
  }
  return valid;
}
"""
CLOSE = BASE.replace("return valid;", "finish dst valid; return valid;")
CLIENT = 'use "left.lorlib"; plugin stage upto 32 publish with quota(Calls);'
PRIVATE = """use "left.lorlib";
stream copy(mut array dst, array input) returns word steps infer {
  for item in input { emit dst item; }
  return 1;
}
plugin stage upto 32 ROUTE then copy publish with quota(Calls);
"""


def rejected(src, old, new):
    invoke("relink", src, old, new)
    expect("cannot prove matching", invoke("relink", src, old, new, "--same", reject=True))


def direct(tmp, src, old, new):
    src.write_text(CLIENT)
    before = tmp / "before.wasm"
    invoke("compile", src, before)
    after = strict(tmp, src, old, new, "after")
    assert before.read_bytes() != after.read_bytes()
    swap = ("--replace", old, new)
    invoke("check", src, *swap, "--replace", new, old, "--same")

    rows, answers = [], []
    for xs, valid, calls, ack in product([[], [7], [7, 9], [1, 2, 3, 4]],
                                         [0, 1, 2, MASK], [0, 1, 2], [False, True]):
        steps, cells = 80*len(xs) + 20, 2*len(xs)
        for work, space, frames in [(steps, cells, 1), (steps-1, cells, 1),
                                    (steps, cells, 0), (steps, max(cells-1, 0), 1)]:
            if work < steps or space < cells or not frames:
                status = 0
            elif not valid or len(xs) % 2:
                status = 1
            elif not calls:
                status = 2
            else:
                status = 4 if ack else 3
            spent = int(status >= 3)
            rows.append((xs, [work, space, frames, calls, valid], ack))
            answers.append(dict(status=status, spent=spent, remaining=calls-spent,
                                sent=xs if spent else None))
    if NODE:
        assert engine(before, rows) == engine(after, rows) == answers
    for args in [(), (*swap, "--same")]:
        expect("invalid status=1 sent=none", invoke("run", src, "7,9", 180, 4, 1, 1, 0, *args))
        expect("refused status=3 sent=[7,9]", invoke("run", src, "7,9", 180, 4, 1, 1, 2,
                                                       "--refuse", *args))

    for clause in ("result", "result != 0", "result == 1", "result & 2",
                   "select(result == 2, 1, 0)"):
        src.write_text(CLIENT.replace("publish", f"accept {clause} publish"))
        expect(AGREES, invoke("relink", src, old, new, "--same"))
    for clause in ("accept 1", "accept result == 0", "accept !result"):
        src.write_text(CLIENT.replace("publish", f"{clause} publish"))
        rejected(src, old, new)
        args = ("run", src, "7,9", MASK, MASK, 1, 1, 0)
        expect("status=4 sent=[7,9]", invoke(*args))
        expect("status=4 sent=[]", invoke(*args, *swap))
    src.write_text(CLIENT.replace("publish", "accept result == 1 publish"))
    filtered = strict(tmp, src, old, new, "filtered")
    for data, valid, status in [("7,9", 1, 4), ("7,9", 2, 1), ("7,9", 0, 1), ("7", 1, 1)]:
        expect(f"status={status} ", invoke("trace", src, "--wasm", filtered, data, MASK, MASK, 1, 1,
                                           valid, *swap, "--same"))
    src.write_text(CLIENT)
    for bad in [CLOSE.replace("finish dst valid", "finish dst 0"),
                CLOSE.replace("return valid", "return 1"),
                CLOSE.replace("row.value", "row.key"),
                BASE.replace("emit dst row.key;", "emit dst row.key; finish dst 0;")]:
        rejected(src, old, provider(tmp, "bad", bad))
    cheaper = provider(tmp, "lower", CLOSE.replace("80*n", "70*n"))
    expect("identical admission gates", invoke("relink", src, old, cheaper, "--same", reject=True))
    src.write_text(CLIENT.replace("publish", "budget steps 80*n + 16 width n publish"))
    expect(AGREES, invoke("relink", src, old, cheaper, "--same"))


def downstream(tmp, src, old, new):
    for tag, route in [("private", ""), ("lookup", "lookup prices stride 2 key 0 into 1 upto 16")]:
        src.write_text(PRIVATE.replace("ROUTE", route))
        image = strict(tmp, src, old, new, tag)
        for path, swap in [(None, ()), (image, ("--replace", old, new, "--same"))]:
            cmd = ("trace", src, *(("--wasm", path) if path else ()), "7,10,8,22", MASK, MASK, 1, 3)
            invalid = invoke(*cmd, 0, *swap)
            expect("status=1 sent=none spent=0 remaining=3", invalid)
            if route:
                expect("queries=[] attempts=[]", invalid)
                missing = invoke(*cmd, 1, "--lookup", "7=70", *swap)
                expect("status=5 sent=none spent=2 remaining=1 queries=[7:70,8:missing]", missing)
                ok = invoke(*cmd, 1, "--lookup", "7=70,8=80", *swap)
                expect("status=4 sent=[7,70,8,80] spent=3 remaining=0 queries=[7:70,8:80]", ok)
            else:
                expect("status=4 sent=[7,10,8,22]", invoke(*cmd, 1, *swap))


def query(tmp, src):
    text = """export preview;
fn matches(array data, word target) returns word steps infer {
  return len(data) == target;
}
stream preview(mut array out, array data, word target) returns word
    budget steps 32*n + 32 width n + 1 {
  emit out 9;
  finish out 1;
  let valid = 0;
  call matches(data, target) into valid;
  for x in data { emit out x; }
  return valid;
}
"""
    marked = text.replace("return valid;", "finish out valid != 0; return valid;")
    left = provider(tmp, "query", text)
    right = provider(tmp, "renamed", marked.replace("valid", "publishable"))
    src.write_text('use "query.lorlib"; plugin preview upto 16 publish with quota(Calls);')
    image = strict(tmp, src, left, right, "query")
    for n, status in [(2, "status=4 sent=[9,2,4]"), (7, "status=1 sent=none")]:
        expect(status, invoke("trace", src, "--wasm", image, "2,4", MASK, MASK, 1, 1, n,
                              "--replace", left, right, "--same"))
    rejected(src, left, provider(tmp, "changed", marked.replace("== target", "!= target")))


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        tmp = Path(folder)
        src = tmp / "client.lor"
        old, new = provider(tmp, "left", BASE), provider(tmp, "right", CLOSE)
        direct(tmp, src, old, new)
        downstream(tmp, src, old, new)
        query(tmp, src)
    print("Checked terminal checkpoints, publication, refusal, admission, handoffs and queries")
