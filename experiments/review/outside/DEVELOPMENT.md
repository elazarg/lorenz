# One development round

Before building the ten test modules we froze the function list and
[decision](DESIGN.md) at `945deee`. We used four [separate loops](development.c)
to exercise the existing ABI and the distribution's wasm32-wasi toolchain.

## Packaging decision

Using `-nostdlib -Wl,--no-entry` with `-lc` in the first development
build added calls to a cleanup wrapper on every invocation. The
checker refused all four at an internal call. Use the standard WASI
**reactor** build for the trial. This clarifies the original no-entry
recipe. There is no main program and no Wasm start section. The linker
gives the reactor an explicit `_initialize` export. Call it once on a
fresh instance before installing the input. The claim is only about
`run`. This excludes startup from all three queue policies.
Use the packaged C library and compiler runtime explicitly because the
two archives can be installed at different roots. Keep `-O2 -flto`.

## General change

Clang unrolled two loops by a factor of four. The main loop advances
to `n` rounded down to a multiple of four. The tail handles `n % 4`
items. A comparison against the endpoint can become an addition of
its two's complement. Without alignment, stepping by four might never
hit the end.

Extend the search to track contiguous bit fields and to propose
alignment of both the cursor and the endpoint, including a negated
endpoint. The [Lean arithmetic](../../../Lorenz/Wasm/Ceiling/Proof.lean)
checks the mask by its low and high parts. The crossing proof still has
to pay for each path and reestablish all proposed facts. No part of the
Wasm semantics, fuel convention or accepted opcodes changed.

| Development case | Before this change, reactor | After, limit 4,096 |
| --- | --- | ---: |
| Sum of bytes | No decreasing counter proved | 32,843 |
| Last matching byte | No decreasing counter proved | 53,339 |
| Groups of three | Unsupported signed comparison | Refused |
| Decimal prefix | 73,738 | 73,738 |

Removing the rounding mask in [both counter tests](../../compiler/ceilings/test_propose.py)
prevents termination at length five. The search refuses both. All ten
earlier [hints](../../compiler/ceilings/hints.json) reproduced exactly.
This completes the single round. Keep these limitations when testing
the ten library functions.
