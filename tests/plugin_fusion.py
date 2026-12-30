"""Validation can move across a visit only when the client cannot see a discarded prefix."""
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

from plugin_same import AGREES, provider, strict
from plugins import MASK, NODE, ROOT, engine, expect, invoke


def totals(split):
    check = "if (v == 0) | (v > limit) { set ok = 0; break; }"
    before = f"for v in input {{ {check} }}" if split else ""
    during = "" if split else check.replace("v ", "delta ")
    return f"""export totals;
stream totals(mut array dst, array input, word limit, word base)
    returns word budget steps 96*n + 48 width n {{
  let ok = limit != 0;
  let sum = base;
  {before}
  if ok {{
    for delta in input {{
      {during}
      set sum = sum + delta;
      emit dst sum;
    }}
  }}
  return ok;
}}
"""


def records(split):
    # Different binder names within a provider and across providers.
    check = "if (q.id == 0) | (q.value > 255) { set ok = 0; break; }"
    before = f"for q in streamData {{ {check} }}" if split else ""
    during = "" if split else check.replace("q.", "row.")
    code = f"""export readings;
stream readings(mut array dst, array streamData {{id,value}}, array muted, word high)
    returns word budget steps (160 + 16*len(muted))*rows(len(streamData),2) + 32
    width rows(len(streamData),2) {{
  let ok = 1;
  {before}
  if ok {{
    for row in streamData {{
      {during}
      if row.value >= high {{
        let skipIt = 0;
        for item in muted {{
          if item == row.id {{ set skipIt = 1; break; }}
        }}
        if skipIt == 0 {{ emit dst row.id; }}
      }}
    }}
  }}
  return ok;
}}
"""
    if split:
        return code.replace("ok", "valid").replace("skipIt = 0", "sendIt = 1").replace(
            "set skipIt = 1", "set sendIt = 0").replace("skipIt == 0", "sendIt")
    return code.replace("row.", "sensor.").replace("for row ", "for sensor ").replace(
        "(sensor.id == 0) | (sensor.value > 255)", "(255 < sensor.value) | (0 == sensor.id)")


DIRECT = 'use "left.lorlib"; plugin totals upto 16 publish with quota(Calls);'
RECORDS = ('use "left.lorlib"; plugin readings(streamData,muted) upto (64,8) '
           'publish with quota(Calls);')


def setup(tmp, client, a, b):
    source = tmp / "client.lor"
    source.write_text(client)
    return source, provider(tmp, "left", a), provider(tmp, "right", b)


def deploy(tmp, client, old, new, name):
    # The proof can use a different schedule internally. Installation still
    # returns the supplier's original compiled image, including its own price.
    original, plain = tmp / f"{name}-old.wasm", tmp / f"{name}-new.wasm"
    swap = ("--replace", old, new)
    invoke("compile", client, original)
    invoke("compile", client, plain, *swap)
    checked = strict(tmp, client, old, new, name)
    assert checked.read_bytes() == plain.read_bytes() != original.read_bytes()
    invoke("check", client, *swap, "--replace", new, old, "--same")
    return original, checked


def replay(images, cases):
    if not NODE:
        return
    rows, answers = [], []
    for xs, args, steps, cells, output in cases:
        for work, room, frames, calls, ack in [
                (steps, cells, 1, 1, True), (steps, cells, 1, MASK, False),
                (steps, cells, 1, 0, True), (steps-1, cells, 1, 1, True),
                (steps, max(cells-1, 0), 1, 1, True), (steps, cells, 0, 1, True)]:
            if work < steps or room < cells or not frames:
                status = 0
            elif output is None:
                status = 1
            elif not calls:
                status = 2
            else:
                status = 4 if ack else 3
            spent = int(status >= 3)
            rows.append((xs, [work, room, frames, calls, *args], ack))
            answers.append(dict(status=status, spent=spent, remaining=calls-spent,
                                sent=output if spent else None))
    assert {x["status"] for x in answers} == set(range(5))
    for image in images:
        assert engine(image, rows) == answers


def accumulated():
    for n in range(4):
        for xs in product((0, 1, 2, MASK), repeat=n):
            for limit, base in product((0, 1, MASK), (0, MASK)):
                result = None
                if limit and all(0 < x <= limit for x in xs):
                    result = [(base + sum(xs[:i+1])) & MASK for i in range(n)]
                yield xs, [limit, base], 96*n + 52, 2*n, result


def filtered():
    items = [(0, 9), (1, 5), (2, 0), (1, 256), (MASK, 255)]
    for k in range(4):
        for group in product(items, repeat=k):
            for tail, muted, high in product(([], [0]), ([], [1, 1]), (0, 5)):
                data = [part for row in group for part in row] + tail
                pay = (160 + 16*len(muted))*k + 36
                cells = len(data) + len(muted) + k
                result = None
                if not tail and all(key and value <= 255 for key, value in group):
                    result = [key for key, value in group if key not in muted and value >= high]
                yield [data, muted], [high], pay, cells, result


def different(client, old, new, request):
    expect("identical admission gates", invoke("relink", client, old, new))
    expect("cannot prove matching", invoke("relink", client, old, new, "--same", reject=True))
    assert invoke("run", client, *request) != invoke("run", client, *request, "--replace", old, new)


def direct(tmp):
    a, b = totals(False), totals(True)
    client, old, new = setup(tmp, DIRECT, a, b)
    replay(deploy(tmp, client, old, new, "sum"), accumulated())
    for lhs, rhs, xs in [
        (a, b.replace("v > limit", "v >= limit"), "5"),
        # The first update raises the threshold for a subsequent visit.
        (a.replace("delta > limit", "delta > sum"), b.replace("v > limit", "v > sum"), "2,5"),
        # A processing break would suppress validation of the trailing zero.
        (a.replace("emit dst sum;", "emit dst sum; break;"),
         b.replace("emit dst sum;", "emit dst sum; break;"), "1,0"),
        (a, b.replace("set ok = 0; break;", "break;"), "0"),
        (a.replace("width n", "width 2*n"),
         b.replace("width n", "width 2*n").replace(
             "in input { if (v", "in input { emit dst v; if (v"),
         "1"),
    ]:
        old.write_text(lhs)
        new.write_text(rhs)
        different(client, old, new, (xs, 10000, 128, 1, 1, 5, 3))
    old.write_text(a)
    new.write_text(b)
    for accept in ("result", "result == 1", "result != 0"):
        client.write_text(DIRECT.replace("publish", f"accept {accept} publish"))
        expect(AGREES, invoke("relink", client, old, new, "--same"))
    for accept in ("1", "!result", "result == 0"):
        client.write_text(DIRECT.replace("publish", f"accept {accept} publish"))
        different(client, old, new, ("1,0", 10000, 128, 1, 1, 5, 3))


def linked(tmp):
    # The guard calls a linked helper and the resulting list goes to a
    # private second stage before it can reach the host.
    chain = """use "left.lorlib";
stream identity(mut array out, array values) returns word steps infer {
  for n in values { emit out n; }
  return 1;
}
plugin totals upto 16 then identity publish with quota(Calls);
"""
    helper = """fn invalid(word value, word hi) returns word steps infer {
  return (value == 0) | (value > hi);
}
"""
    client, old, new = setup(tmp, chain, totals(False), totals(True))
    for path, name in [(old, "delta"), (new, "v")]:
        src = path.read_text().replace("stream totals", helper + "stream totals")
        src = src.replace(f"({name} == 0) | ({name} > limit)", f"invalid({name}, limit)")
        path.write_text(src)
    strict(tmp, client, old, new, "chain")
    new.write_text(new.read_text().replace("value > hi", "value >= hi"))
    different(client, old, new, ("5", 10000, 128, 1, 1, 5, 3))


def table(tmp):
    a, b = records(False), records(True)
    client, old, new = setup(tmp, RECORDS, a, b)
    replay(deploy(tmp, client, old, new, "rows"), filtered())
    for lhs, rhs, xs in [
        (a, b.replace("q.value > 255", "q.id > 255"), "1,256"),
        (a, b.replace("item == row.id", "item == row.value"), "1,5"),
        (a, b.replace("set valid = 0", "set valid = 1"), "0,5"),
        (a, b.replace("if valid", "if !valid"), "2,5"),
    ]:
        old.write_text(lhs)
        new.write_text(rhs)
        different(client, old, new, (xs, "--reader", "1", 10000, 128, 1, 1, 4))

    # Combine field renaming, reordered range checks, a reversed private
    # flag, a checkpoint and an explicit client predicate in one proof.
    new.write_text(b.replace("return valid;", "finish dst valid; return valid;"))
    client.write_text(RECORDS.replace("publish", "accept result == 1 publish"))
    expect(AGREES, invoke("relink", client, old, new, "--same"))
    new.write_text(b)
    client.write_text(RECORDS.replace("publish", "accept result == 0 publish"))
    different(client, old, new, ("2,5,0,5", "--reader", "1", 10000, 128, 1, 1, 4))


def history(tmp):
    # One independently written supplier opted for pre-validation.
    fourth = ROOT / "experiments/review/booking/attempts/4"
    deploy(tmp, fourth / "design/client.lor", fourth / "design/bins.lorlib",
           fourth / "supply/swap.lorlib", "warehouse")


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        tmp = Path(folder)
        direct(tmp)
        linked(tmp)
        table(tmp)
        history(tmp)
    print("Compared fused and separate validation on totals, telemetry and warehouse offers")
