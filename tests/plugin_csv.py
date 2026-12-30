"""Exercise the CSV column plugin against Python's CSV reader and a real byte file."""

from itertools import product
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory
import csv
import io
import json
import re
import subprocess

from plugins import EX, NODE, ROOT, engine, expect, invoke, trace

SOURCE = EX / "csv-column.lor"
SAMPLE = ('id,path,year\r\n1,"notes, Q1.txt",2025\r\n'
          '2,"A ""quote""\nand newline",2026\r\n3,été,2026').encode()
OUTPUT = 'notes, Q1.txt\0A "quote"\nand newline\0été\0'.encode()

# Python's strict reader permits quotes in bare fields and bare CR separators.
# Restrict those two syntactic choices before asking it to decode the rows.
FIELD = rb'(?:"(?:[^"]|"")*"|[^",\r\n]*)'
ROW = FIELD + rb'(?:,' + FIELD + rb')*'
TABLE = re.compile(ROW + rb'(?:\r?\n' + ROW + rb')*')


def oracle(words, column, skip):
    if not column or skip > 1 or any(not 1 <= b <= 255 for b in words):
        return None
    raw = bytes(words)
    if not TABLE.fullmatch(raw):
        return None
    # Latin-1 is a reversible mapping for arbitrary bytes, including UTF-8 input.
    rows = list(csv.reader(io.StringIO(raw.decode("latin1"), newline=""), strict=True))
    if not rows or column > len(rows[0]) or any(len(r) != len(rows[0]) for r in rows):
        return None
    return b"".join(row[column - 1].encode("latin1") + b"\0" for row in rows[skip:])


def request(data, column=1, skip=0, short=None, calls=1, accept=True):
    n = len(data)
    budget = [77 * n + 63, 2 * n + 1, 1]
    if short is not None:
        budget[short] -= 1
    payload = oracle(data, column, skip)
    if short is not None or n > 8191:
        status = 0
    elif payload is None:
        status = 1
    elif not calls:
        status = 2
    else:
        status = 4 if accept else 3
    spent = int(status >= 3)
    reply = dict(status=status, sent=list(payload) if spent else None, spent=spent, remaining=calls - spent)
    return (list(data), [*budget, calls, column, skip], accept), reply


def examples():
    assert oracle(SAMPLE, 2, 1) == OUTPUT
    for column in (0, 1, 2, 3, 4, 4294967295):
        for skip in (0, 1, 2):
            yield request(SAMPLE, column, skip)
    for short in (0, 1, 2):
        yield request(SAMPLE, 2, 1, short=short)
    yield request(SAMPLE, 2, 1, calls=0)
    yield request(SAMPLE, 2, 1, calls=3, accept=False)
    for data in (b'a,b\n', b',\n,', b'1,2\n3,""\n', b'\xff,\x80', b'"\r\n",x', b'aaa,'):
        yield request(data, 2, 1)
    for data in (b'', b'\n', b'x\n\n', b'x\r', b'x\ry', b'a,"b', b'a,b"c', b'"x"y',
                 b'a\x00,b', [256], [4294967295], b'a,b\nx', b'a\nx,y', SAMPLE + b'\n"'):
        assert oracle(data, 1, 0) is None
        yield request(data)
    yield request(b'bad"quote', calls=0)
    yield request(b'x' * 4096)


def generated():
    for n in range(6):
        for values in product(b'a,"\r\n', repeat=n):
            yield request(values)
    rng = Random(9083)
    for _ in range(100):
        width = rng.randrange(1, 7)
        output = io.StringIO(newline="")
        writer = csv.writer(output)
        for _ in range(rng.randrange(1, 9)):
            writer.writerow(rng.choices(['', ',', '"', 'a\nb', 'a\rb', 'é', 'a,"b"', '7'], k=width))
        data = output.getvalue().encode()
        yield request(data if rng.randrange(2) else data[:-2], rng.randint(1, width), rng.randrange(2))
    for n in (4097, 8191, 8192):
        yield request(b'x' * n)


def check_sent(text, expected):
    sent = expected["sent"]
    payload = "none" if sent is None else json.dumps(sent, separators=(",", ":"))
    expect(f'status={expected["status"]} sent={payload} spent={expected["spent"]} '
           f'remaining={expected["remaining"]}', text)


def file_input(tmp):
    path = tmp / "data.csv"
    for data in (b"", SAMPLE, SAMPLE + b'"', b"\0", b"\x80,\xff", b"x"*4097,
                 b"x"*8191, b"x"*8192):
        path.write_bytes(data)
        (xs, args, _), reply = request(data)
        check_sent(invoke("run", SOURCE, "--bytes", path, *args), reply)
        if len(data) in (4097, 8191, 8192):
            wire = ",".join(map(str, xs))
            if len(data) == 8192:
                expect("CSV exceeds 8191 words", invoke("run", SOURCE, wire, *args, reject=True))
            else:
                check_sent(invoke("run", SOURCE, wire, *args), reply)
                check_sent(invoke("trace", SOURCE, wire, *args), reply)
        if len(data) <= 4096:
            csv_input = ",".join(map(str, xs)) or "-"
            for caps in [args, [0, *args[1:]], [args[0], 0, *args[2:]],
                         [*args[:2], 0, *args[3:]]]:
                actual = invoke("trace", SOURCE, "--bytes", path, *caps)
                assert actual == invoke("trace", SOURCE, csv_input, *caps)
        elif len(data) > 8191:
            expect("ops=6", invoke("trace", SOURCE, "--bytes", path, *args))
        else:
            # Long scans repeatedly read the original column parameter.
            # Replaying them must keep the same path and payload.
            trace_text = invoke("trace", SOURCE, "--bytes", path, *args)
            check_sent(trace_text, reply)
            expect(f"ops={77 * len(data) + 102} ", trace_text)
    # Even the largest u32 size should reach only the first gate. A
    # sparse file tests the staging decision without allocating its data.
    with path.open("wb") as file:
        file.truncate(2**32 - 1)
        expect("ops=6", invoke("trace", SOURCE, "--bytes", path, *args))
        file.truncate(2**32)
        expect("32 bits", invoke("run", SOURCE, "--bytes", path, *args, reject=True))
    path.unlink()
    expect("cannot read", invoke("run", SOURCE, "--bytes", path, *args, reject=True))
    expect("regular", invoke("run", SOURCE, "--bytes", tmp, *args, reject=True))
    expect("word arguments", invoke("run", SOURCE, "--bytes", path, *args[:-1], reject=True))


def host(tmp, wasm):
    source, destination = tmp / "files.csv", tmp / "paths.bin"
    args = request(SAMPLE, 2, 1)[0][1]

    def run():
        cmd = [NODE, ROOT / "tools/plugin.mjs", wasm, "--bytes", source,
               *map(str, args), "--write", destination]
        return json.loads(subprocess.check_output(cmd, timeout=10))

    source.write_bytes(SAMPLE[:-1] + b'"')
    assert run()["status"] == 1 and not destination.exists()
    source.write_bytes(SAMPLE)
    assert run()["status"] == 4 and destination.read_bytes() == OUTPUT
    destination.write_bytes(b"existing")
    assert run()["status"] == 3 and destination.read_bytes() == b"existing"


def check(tmp):
    wasm = tmp / "csv.wasm"
    caps = ("--pages", 1, "--allow", "Calls=1")
    compiled = invoke("compile", SOURCE, wasm, *caps)
    assert invoke("certify", SOURCE, wasm, *caps) == compiled
    fixed = list(examples())
    for (xs, args, accept), reply in fixed:
        wire = ",".join(map(str, xs)) or "-"
        text = invoke("run", SOURCE, wire, *args, *([] if accept else ["--refuse"]))
        check_sent(text, reply)
    trace(SOURCE, wasm, [row for row, _ in fixed[:24]])
    file_input(tmp)
    print(f"Checked CSV extraction with {len(fixed)} source requests")
    if NODE:
        cases = fixed + list(generated())
        results = engine(wasm, [params for params, _ in cases])
        for (params, expected), actual in zip(cases, results, strict=True):
            assert actual == expected, (params[0][:40], params[1:], actual, expected)
        host(tmp, wasm)
        print(f"Checked {len(cases)} CSV requests on Node and three file writes")


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        check(Path(folder))
