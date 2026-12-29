"""Recheck original LLVM flag consumers, including partial waves and changed images.

Run from the repository root with LLVM 21. The oracle uses unbounded
integer arithmetic. No native driver or hardware is required.
"""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
from unittest.mock import patch

from native import (EXTRA, HOLDOUT, PROFILE, ROOT, THREADS, amdgpu, expressions,
                    gfx90a, gpu, llvm_word)

# Keep the three prior misses separate from the focused follow-up cases.
PRIOR = {
    "isZero": (EXTRA["isZero"], lambda x: x == 0),
    "compareEq": (EXTRA["compareEq"], lambda x, y: x == y),
    "pageCount": (HOLDOUT["pageCount"], lambda x: (x + 4095) // 4096),
}
MORE = {
    "notZero": ("x != 0", lambda x: bool(x)),
    "different": ("y != x", lambda x, y: x != y),
    "fullWord": ("x == 4294967295", lambda x: x == 2**32 - 1),
    "inlineEnd": ("x == 64", lambda x: x == 64),
    "headerKind": ("(x & 31) == 17", lambda x: x % 32 == 17),
    "emptyUnion": ("(x | y) == 0", lambda x, y: x == y == 0),
    "countChunks": ("(x >> 6) + ((x & 63) != 0)", lambda x: (x + 63) // 64),
    "countChunksPlus": ("(x >> 9) + ((x & 511) != 0)", lambda x: (x + 511) // 512),
    "countMatches": ("x + (x == y)", lambda x, y: x + int(x == y)),
}


def reject(args, path, reason):
    try:
        gpu.check(args, "--certify", path)
    except ValueError as e:
        if reason in str(e):
            return
        raise
    raise AssertionError(f"expected rejection for {reason}")


def controls(root, args, image):
    """Change linked code without touching the descriptor or moving any addresses."""
    path = root / "changed.hsaco"

    def mutate(old, new, reason, *, mismatch=False):
        changed = gfx90a.change(image, old, new)
        path.write_bytes(changed)
        gpu.check(args, "--inspect", path)
        reject(args, path, reason)
        if mismatch:
            expr = PRIOR[args.name][0]
            try:
                gfx90a.replay(changed, 1001, expr, Counter())
            except ValueError as error:
                if "wrong output" in str(error):
                    return
                raise
            raise AssertionError("expected the changed arithmetic to alter a lane")

    if args.name == "isZero":
        compare = "v_cmp_eq_u32_e32 vcc, 0, v2"
        mask = "v_cndmask_b32_e64 v2, 0, 1, vcc"
        mutate(compare, compare.replace("_eq_", "_ne_"), "native arithmetic", mismatch=True)
        mutate(mask, mask.replace("0, 1", "1, 0"), "zero, one and VCC", mismatch=True)
        mutate(mask, mask.replace("vcc", "s[0:1]"), "zero, one and VCC")
        mutate(mask, mask.replace("v2", "v3"), "overwrite of address")
        # Place the existing wait between compare and consumer. The
        # arithmetic instruction now also reads a pending load.
        wait, cmp = gfx90a.assemble(["s_waitcnt vmcnt(0)", compare])
        path.write_bytes(gfx90a.replace_once(image, wait + cmp, cmp + wait))
        reject(args, path, "unsupported gfx90a")
    elif args.name == "pageCount":
        compare = "v_cmp_ne_u32_e32 vcc, 0, v2"
        carry = "v_addc_co_u32_e32 v2, vcc, 0, v4, vcc"
        mutate(compare, compare.replace("_ne_", "_eq_"), "native arithmetic", mismatch=True)
        mutate(carry, carry.replace(", 0,", ", 1,"), "zero addend", mismatch=True)
        mutate(carry, carry.replace("v4", "v3"), "reserved v3")


def run(root, cli, previous, cases, items, modes, stats):
    src = root / "flags.lorlib"
    src.write_text(expressions({k: e for k, (e, _) in cases.items()}) + "\n" +
                   "\n".join(f"gpu {k} {{ items {items}; threads {THREADS}; }}" for k in cases))
    for name, (expr, _) in cases.items():
        args = SimpleNamespace(lorenz=cli, source=src, name=name, profile=PROFILE)
        request = gpu.check(args)
        word = llvm_word.lower_word(src, name, lorenz=cli)
        for mode in modes:
            path = root / f"{name}-{mode}-{items}.hsaco"
            report = amdgpu.build(word.wasm, items, THREADS, path, mode=mode)
            _, text = gpu.certify(args, path, request, report)
            assert "resident_groups=4" in text
            if previous:
                reject(SimpleNamespace(**(vars(args) | {"lorenz": previous})), path,
                       "unsupported gfx90a")
            image = path.read_bytes()
            gfx90a.replay(image, items, expr, stats)
            if mode == "O1" and items == 1001 and name in PRIOR:
                controls(root, args, image)
    print(f"{len(cases) * len(modes)} certified and replayed at {items} items")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--lorenz", type=Path, default=ROOT / ".lake/build/bin/lorenz")
    parser.add_argument("--previous", type=Path, help="saved checker from 8d1fe0f")
    args = parser.parse_args()
    if not __debug__:
        parser.error("this experiment requires Python assertions")
    reference = {e: f for e, f in (PRIOR | MORE).values()}
    stats = Counter()
    with TemporaryDirectory() as temp, patch.dict(gfx90a.REFERENCE, reference):
        root = Path(temp)
        run(root, args.lorenz, args.previous, PRIOR, 1001, ("O1", "O2", "O3"), stats)
        for items in (1001, 1024):
            run(root, args.lorenz, args.previous, MORE, items, ("O1", "O2"), stats)
    print(f"{stats['s_endpgm']} waves, {stats['active']} active and {stats['idle']} idle lanes")
    print("Rejected eight changes to linked objects, observed four wrong lane results")


if __name__ == "__main__":
    main()
