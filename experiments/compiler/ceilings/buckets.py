"""Get independent fixed-cap proofs for the length classes in quotes.mjs."""
import json
from pathlib import Path
import sys

from check import build, check
from replay import subjects


def caps(limit):
    n = 32
    while n < limit:
        yield n
        n *= 2
    yield limit


def compare(folder):
    guests = subjects(folder)
    build()
    for name in ("frame-1", "warehouse-1", "7"):
        raw, limit, _ = guests[name]
        for cap in caps(limit):
            result, _ = check(raw, cap)
            print(json.dumps(dict(name=name, **result)), flush=True)


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) != 2:
        raise SystemExit("usage: python3 -B buckets.py MODULE_DIRECTORY")
    compare(Path(sys.argv[1]))
