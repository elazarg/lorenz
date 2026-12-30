"""Check capacity carried between visits, including late validation failures."""
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

from plugin_csv import check_sent
from plugin_meter import Module
from plugins import EX, MASK, NODE, ROOT, WABT, engine, expect, invoke, report

SOURCE = EX / "unpack.lor"
LIMIT = 3276


def unpack(words):
    if len(words) % 2 or any(not 1 <= x <= 8 for x in words[::2]):
        return None
    return [v for k, v in zip(words[::2], words[1::2]) for _ in range(k)]


def exit_width(tmp):
    # A width of t*q in the original contract precludes swapping in a
    # provider that advertises q, since t may be zero. Price each request
    # at one possible write. The body of the scan stays unchanged.
    provider = tmp / "scan.lorlib"
    replacement = tmp / "index.lorlib"
    src = tmp / "same-client.lor"
    old = (ROOT / "experiments/review/lookup/scan.lor").read_text()
    fast = (EX / "gather-valid.lorlib").read_text()

    def library(program):
        return "export gatherValid;\n" + program.split("plugin gatherValid")[0]

    replacement.write_text(fast)
    src.write_text("""use "scan.lorlib";
plugin gatherValid(table, indexes) upto 4096
  budget steps 14*len(indexes)*len(table) + 9*len(indexes) + 7
  width len(indexes) publish with quota(Calls);
""")
    provider.write_text(library(old))
    expect("width estimate", invoke("check", src, reject=True))
    narrow = library(old).replace("width len(indexes)*len(table)", "width len(indexes)")
    provider.write_text(narrow)
    expect("width proof by break structural=16777216", invoke("price", src, "gatherValid", 4096))
    fixed = invoke("growth", src, "gatherValid", "--fixed", "indexes", 4, "--at", 4096)
    expect("proved width<=4 growth=Theta(1)", fixed)
    expect("expanded width<=n*4 growth=Theta(n)", fixed)
    expect("identical admission gates", invoke("relink", src, provider, replacement))
    for i, extra in enumerate([(), ("--replace", provider, replacement)]):
        file = tmp / f"lookup-{i}.wasm"
        text = invoke("compile", src, file, "--pages", 1, "--lengths", "4096,4", *extra)
        expect("steps<=229423 cells<=4104", text)
        assert invoke("certify", src, file, "--lengths", "4096,4", *extra) == text
        expect("cells<=128", invoke("price", src, 0, 64, *extra))
        if NODE:
            rows = [[[[35,17,42,3], keys], [206, cells, 1, 1], True]
                    for keys, cells in [([2,0,2], 10), ([2,0,2], 9), ([2,4,2], 10)]]
            replies = engine(file, rows)
            assert [r["status"] for r in replies] == [4, 0, 1]
            assert replies[0]["sent"] == [42, 35, 42]
    provider.write_text(narrow.replace("break;", ""))
    expect("width estimate", invoke("check", src, reject=True))
    print("Checked early-exit width, fixed reader prices and a swap under the same one-page budget")


def proofs(tmp):
    text = invoke("price", SOURCE, "unpack", 100)
    expect("width=400", text)
    expect("width proof word=haveCount saved=[0, 4] per_visit=4 structural=800", text)
    growth = invoke("growth", SOURCE, "unpack", "--at", 10)
    expect("expanded width<=8*n", growth)
    expect("proved width<=4*n", growth)
    src = SOURCE.read_text()
    f = tmp / "check.lor"
    contract = src.replace("steps infer", "budget steps 60*n+12 width 4*n")
    f.write_text(contract)
    invoke("check", f)
    # A wider promise is still what a separate client can count on.
    f.write_text(contract.replace("width 4*n", "width 8*n").replace(
        "upto 3276", "upto 3276 budget steps 60*n+12 width 4*n"))
    expect("cannot prove", invoke("check", f, reject=True))
    # Denial, break or rollback cannot conceal a write beyond the price.
    for change in [
        contract.replace("width 4*n", "width 3*n"),
        contract.replace("set haveCount = 0;", ""),
        contract.replace("let haveCount = 0;", "let haveCount = 1;"),
        contract.replace("break;", "emit out 0; " * 5 + "finish out 0; break;"),
        contract.replace("return haveCount", "emit out 0; return haveCount"),
        contract.replace("set haveCount = 1;", "set haveCount = 1; emit out 42;"),
    ]:
        assert change != contract
        f.write_text(change)
        expect("cannot prove 'unpack' width", invoke("check", f, reject=True))

    # Every two visits fund a pair. A single remaining word funds the flush.
    delayed = """stream pair(mut array d, array a) returns word budget steps 50*n+30 width n {
      let held = 0;
      let prior = 0;
      for x in a {
        if held { emit d prior; emit d x; set held = 0; }
        else { set prior = x; set held = 1; }
      }
      if 1 == held { emit d prior; }
      return 1;
    }
    plugin pair upto 42 publish with quota(Calls);
    """
    f.write_text(delayed)
    expect("saved=[0, 1]", invoke("price", f, "pair", 4))
    for xs in ([], [2], [2, 3], [2, 3, 4]):
        data = ",".join(map(str, xs))
        run = invoke("run", f, data or "-", 50 * len(xs) + 34, 2 * len(xs), 1, 1)
        expect(f"sent=[{data}]", run)
    f.write_text(delayed.replace("if 1 == held", "if 0 == held"))
    expect("cannot prove", invoke("check", f, reject=True))

    # The first two visits of this sliding window cannot flush a full
    # prefix. The third onward can each produce one word.
    window = """stream dropMarker(mut array d, array a) returns word budget steps 30*n+30 width n {
      let x = 256;
      let y = 256;
      for v in a {
        if x != 256 { emit d x; }
        set x = y;
        set y = v;
      }
      if x != 256 { emit d x; }
      if y != 256 { emit d y; }
      return 1;
    }
    plugin dropMarker upto 8192 publish with quota(Calls);
    """
    f.write_text(window)
    expect("width proof prefix=[0, 1, 2, 3, 4]", invoke("price", f, "dropMarker", 8))
    for xs in ([], [1], [256], [2, 3], [0, MASK, 3], [4, 256, 5, 256, 6, 7]):
        run = invoke("run", f, ",".join(map(str, xs)) or "-", 30*len(xs)+34, 2*len(xs), 1, 1)
        expected = [v for v in xs if v != 256]
        check_sent(run, dict(status=4, sent=expected, spent=1, remaining=0))
    for change in [
        window.replace("let y = 256;", "let y = 255;"),
        window.replace("let y = 256;", "let y = len(a);"),
        window.replace("emit d y;", "emit d y; emit d y;"),
        window.replace("set x = y;", "if v == 8 { emit d 7; } set x = y;"),
        window.replace("set y = v;", "set y = v; emit d v; finish d 0;"),
    ]:
        f.write_text(change)
        expect("cannot prove", invoke("check", f, reject=True))


def check(tmp):
    wasm = tmp / "unpack.wasm"
    caps = ["--pages", 1]
    cost = invoke("compile", SOURCE, wasm, *caps)
    assert invoke("certify", SOURCE, wasm, *caps) == cost
    bill = report(cost)
    meter = Module(wasm.read_bytes()) if WABT else None
    cases = []

    def add(words, *, short=None, calls=1, ack=True, replay=True):
        n = len(words)
        budget = [48*n+13, 5*n, 1, calls]
        if short is not None:
            budget[short] -= 1
        payload = unpack(words)
        if short is not None or n > LIMIT:
            status = 0
        elif payload is None:
            status = 1
        elif not calls:
            status = 2
        else:
            status = 4 if ack else 3
        spent = int(status >= 3)
        want = dict(status=status, sent=payload if spent else None,
                    spent=spent, remaining=calls-spent)
        cases.append(((words, budget, ack), want))
        if not replay:
            return
        csv = ",".join(map(str, words)) or "-"
        result = invoke("trace", SOURCE, csv, *budget, *([] if ack else ["--refuse"]))
        check_sent(result, want)
        if meter:
            got = meter.run(words, [n, *budget], ack, limit=bill["ops"])
            assert (got.status, got.sent) == (status, want["sent"])
            expect(f"ops={got.ops} stack={got.stack} control={got.control}", result)
            assert got.stores <= 4*n and got.loads <= n
            if status == 0:
                assert got.loads == got.stores == 0
            if status >= 2:
                assert got.stores == len(payload)

    for xs in ([], [0], [8], [8, 17], [9, 12], [MASK, 1], [8, MASK, 0, 2],
               [1, MASK, 2, 0], [8, 0] * (LIMIT//2), [8, 0] * (LIMIT//2) + [8]):
        add(xs)
    for i in range(3):
        add([8, 17], short=i)
    add([8, 17], calls=0)
    add([8, 17], calls=3, ack=False)
    if NODE:
        for n in range(1, 6):
            for xs in product((0, 1, 3, 8, 9, MASK), repeat=n):
                add(list(xs), replay=False)
        actual = engine(wasm, [args for args, _ in cases])
        for (args, want), got in zip(cases, actual, strict=True):
            assert got == want, (args[0][:12], want, got)
    print(f"Checked output capacity on {len(cases)} requests (Node={bool(NODE)}, WABT={bool(meter)})")


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        exit_width(Path(folder))
        proofs(Path(folder))
        check(Path(folder))
