"""Compare checked Wasm from bounded repeats and ordinary source controls."""
from itertools import cycle, islice
import json
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "tests"))
from plugin_csv import check_sent
from plugin_meter import MASK, Module
from plugins import EX, engine, invoke, report

N = 64
EDGES = [0, 1, 127, 128, 255, 16383, 16384, 624485, 2097151, 2097152, 268435455, 268435456, MASK]


def leb128(words):
    result = []
    for x in words:
        while x >= 128:
            x, digit = divmod(x, 128)
            result.append(digit + 128)
        result.append(x)
    return result


def unpack(words, bound):
    if len(words) % 2 or any(not 1 <= k <= bound for k in words[::2]):
        return None
    return [x for k, x in zip(words[::2], words[1::2]) for _ in range(k)]


def large(folder):
    # Generate an eight-branch binary decomposition instead of committing
    # 255 copies of the same statement. Use the same parser and entry.
    src = (EX / "unpack-repeat.lor").read_text()
    src = src[src.index("stream unpack"):]
    src = re.sub(r"\b8\b", "255", src).replace("upto 3276", "upto 126")
    loop = "repeat min(count, 255) { emit out x; }"
    assert src.count(loop) == 1
    arms = [f"if count & {k} {{ " + "emit out x; "*k + "}" for k in (1, 2, 4, 8, 16, 32, 64, 128)]
    flat, counted = folder / "bits.lor", folder / "counted.lor"
    flat.write_text(src.replace(loop, "\n      ".join(arms)))
    counted.write_text(src)
    return [("RLE 255 by bits", flat), ("RLE 255 repeat", counted)]


def profiles(bound):
    if not bound:
        return [[0]*N, list(islice(cycle(EDGES), N)), [MASK]*N]
    counts = list(range(1, 9)) if bound == 8 else [1, 2, 3, 7, 8, 127, 128, 255]
    return [[v for i, k in enumerate(islice(cycle(pattern), N//2)) for v in (k, i)]
            for pattern in ([1], counts, [bound])]


def build(folder, src, *opts):
    binary = folder / (src.stem + "".join(opts) + ".wasm")
    caps = report(invoke("compile", src, binary, *opts))
    q = json.loads(invoke("certify", src, binary, "--lengths", N, "--quote-json"))
    guest, source = q["guest"], q["source"]
    assert guest["ops"] <= caps["ops"]
    reservation = (source["steps"], source["cells"], guest["bytes"], guest["pages"], guest["ops"], caps["ops"])
    return binary, reservation


def measure(src, binary, bound, reservation, grant):
    meter = Module(binary.read_bytes())
    samples = profiles(bound)
    rows = [(xs, grant, True) for xs in samples]
    checks = [[255, 7], [256, 7], [2, 7, 0, 9]] if bound else [[255], [624485]]
    if bound:
        extra = [[k, MASK] for k in range(bound+1)] + [[bound+1, 7], [MASK, 7], [1]]
    else:
        extra = [EDGES, [MASK]]
    rows.extend((xs, grant, True) for xs in [[], *checks, *extra])
    steps, cells = reservation[:2]
    for s, c, calls, ack in [(steps, cells, 1, True), (steps-1, cells, 1, True),
                             (steps, cells-1, 1, True), (steps, cells, 0, True), (steps, cells, 1, False)]:
        rows.append((samples[1], [s, c, 1, calls], ack))

    replies = engine(binary, rows)
    work, ops = [], []
    for i, ((xs, args, ack), reply) in enumerate(zip(rows, replies, strict=True)):
        expected = unpack(xs, bound) if bound else leb128(xs)
        if args[0] < steps or args[1] < cells:  # Only the two 64-word shortfall probes.
            assert len(xs) == N
            status = 0
        elif expected is None:
            status = 1
        elif not args[3]:
            status = 2
        else:
            status = 4 if ack else 3
        spent = int(status >= 3)
        sent = expected if spent else None
        assert reply == dict(status=status, sent=sent, spent=spent, remaining=args[3]-spent)
        if xs in checks:
            check_sent(invoke("run", src, ",".join(map(str, xs)), *args), reply)
        cap = reservation[4] if len(xs) == N else reservation[5]
        r = meter.run(xs, [len(xs), *args], ack, limit=cap)
        assert (r.status, r.sent) == (status, sent)
        if i < len(samples):
            text = invoke("trace", src, "--wasm", binary, ",".join(map(str, xs)), *args)
            assert f"ops={r.ops} " in text and r.stores == len(sent)
            assert json.loads(re.search(r"status=4 sent=(\S+)", text)[1]) == sent
            work.append(int(re.search(r"work=(\d+)", text)[1]))
            ops.append(r.ops)
    return (*work, *ops)


def table(columns, rows):
    print("| Program | " + " | ".join(columns) + " |")
    print("| --- |" + " ---: |"*len(columns))
    for label, values in rows:
        print(f"| {label} | " + " | ".join(f"{v:,}" for v in values) + " |")
    print()


def main(folder):
    assert leb128([255, 624485]) == [255, 1, 229, 142, 38]
    sizes, measured = [], []
    for bound, programs in [
        (8, [("RLE 8 original", EX / "unpack.lor"), ("RLE 8 ladder", HERE / "unpack-ladder.lor"),
             ("RLE 8 repeat", EX / "unpack-repeat.lor")]),
        (None, [("ULEB128 ladder", HERE / "varint-unrolled.lor"), ("ULEB128 repeat", EX / "varint.lor")]),
        (255, large(folder)),
    ]:
        builds = []
        for name, src in programs:
            if name.endswith(" repeat"):
                builds.append((name + " baseline", src, *build(folder, src, "--baseline")))
                if not bound:
                    builds.append((name + " compact", src, *build(folder, src, "--min", "bytes")))
            builds.append((name, src, *build(folder, src)))
        # Use identical grants within each family, including the unchanged client.
        grant = [max(row[i] for _, _, _, row in builds) for i in range(2)] + [1, 1]
        for label, src, binary, reservation in builds:
            sizes.append((label, reservation))
            measured.append((label, measure(src, binary, bound, reservation, grant)))
    print("## Certified bounds and module size\n")
    table(["Steps", "Cells", "Bytes", "Pages", "Guest cap", "Deployment cap"], sizes)
    print("## Measured costs on 64 input words\n")
    table(["Steps short", "Steps mixed", "Steps long", "Ops short", "Ops mixed", "Ops long"], measured)


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        main(Path(directory))
