# Where a check stops

Run `python3 -B tests/wasm_limits.py` from the repository root after
`lake build lorenz`. The [fixtures](../../tests/wasm_limits.py) generate their
own small modules and source texts. If installed, WABT also validates
successful word modules, and Node runs the reservation and quota cases.

A program can fit the source budget and exceed the compiler's work
allowance. A pure helper that increments an input 129 times illustrates
this difference. The compile-time interpreter produces 129 on zero.
Compiling the helper for arbitrary arguments exceeds the symbolic
loop limit of 128. The failed compile leaves the output path unused.

## Observed boundaries

| Quantity | Last passing case tested | First failing case tested |
| --- | ---: | ---: |
| Source file bytes | 65,536 | 65,537 |
| Top-level `comptime` declarations | 256 | 257 |
| Decimal digits in a repeat count | 20 | 21 |
| Word parameters | 64 | 65 |
| WebAssembly locals including parameters | 4,096 | 4,097 |
| Function body bytes including local declarations | 262,144 | 262,145 |
| Expression depth including the leaf | 512 | 513 |
| Nodes in a reconstructed word term | 4,096 | 4,097 |
| Cumulative reconstruction work | 1,048,576 | 1,048,577 |
| Bytes in an unsigned receipt field | 32 | 33 |
| Width of one reservation | 4,096 | 4,097 |

The reconstruction tests use computations whose values are discarded.
A chain of `n` nodes incurs `1 + … + n` work because each prefix is
checked. The fixture sums those costs to the limit, including a final
parameter read, then adds one unit. A second case reaches the term limit
through substitution of shared values across local assignments. Both
overruns are inconclusive.

With a width of 4,096 the caller needs one more cell for the array itself.
At one cell the shortfall is 4,096. At 4,096 cells it is one. At 4,097
cells the reservation succeeds and cancellation retains the new capacity.
All three paths need 4,100 steps of opening credit and charge five units
of work. The quota test separately exercises a split refused by
4,294,967,295 units.

The suite also checks both signs at the limits of i32, legal padded
encodings, truncated or overflowing integers, missing local values and
a sparse file one byte over the 16 MiB module cap. These are regression
tests against the current implementation. They establish no general
bound on verifier memory, host stack use or wall time.
