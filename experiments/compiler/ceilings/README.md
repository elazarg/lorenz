# Prove a guest instruction ceiling from Wasm bytes

This source-tree experiment checks a restricted subset of integer Wasm.
Supply the bytes, the export `run` and an upper limit for its first
argument. It needs no source code, assumed loop counts or fixed input
data. The theorem bounds guest instructions, including work on a
prefix that ends in a trap.

**Scope.** Ten distinct binaries have proofs developed after seeing
the programs. In the [outside trial](../../review/outside/RESULTS.md)
the frozen reader refused eight of ten existing library functions.
Only two could have passed, and search found a proof for neither.
We retain the proofs and replay tools as a research result.
The downloadable `lorenz` executable checks programs in its own language.

See [reserving by length](Prices.md), [comparison with Wanalyze](Wanalyze.md)
and [why Shopify Functions fall outside this model](Host.md).

## Try one module

From the source tree, use the project's Lean toolchain, WABT and
Python 3.10 or later. For automatic proof search make
`z3-solver==4.13.3.0` available in Python. For this example also use
[the original clang and Node setup](../../review/suppliers/PIN.md).
Run these commands at the repository root.

```sh
tool=experiments/compiler/ceilings
cases=experiments/review/ceilings
work=$(mktemp -d)
node "$cases/holdout/build.mjs" frame "$cases/attempts/frame-1/supplier.c" "$work/frame.wasm"
python3 -B "$tool/check.py" "$work/frame.wasm" 4096 --proof "$work/Frame.lean"
lake env lean "$work/Frame.lean"
```

Expect a JSON record with the module SHA-256, export `run`, limit
4,096 and 126,990 guest instructions. The hash identifies the build.
The theorem embeds **the actual bytes**. Keep the length check in
the caller, bind the quote to those bytes and use the same instruction
accounting.

To separate search and checking, redirect the output of
`python3 -B "$tool/propose.py" "$work/frame.wasm" 4096` to a JSON file.
Pass that file to `check.py` with `--hint FILE`. Checking a saved hint
needs no Z3. `--proof FILE` writes a new file only after the kernel
accepts the claim. A refusal or timeout leaves the budget unknown.

## What is proved

For every unsigned first argument up to the given limit, all values
of the remaining arguments and **every finite prefix** of a guest run,
the attempted instruction count is at most the quoted bound. Entering
a block or loop costs one. A back edge lands inside the loop. `end` is
free. Attempting an import costs one even if the host interrupts it.
The meter counts neither host work nor any re-entry. A host must account
for each invocation separately.

The [reader](../../../Lorenz/Wasm/Ceiling/Decode.lean) requires a defined
`run(i32, …) → i32`, integer operands, void labels, empty stacks at
branches after consuming the condition, and direct calls to imports only.
It rejects internal calls, `if`, signed i32 comparisons, floating point
and indirect calls. It cannot directly handle a no-argument entry
point. The [execution model](../../../Lorenz/Wasm/Ceiling/Semantics.lean)
keeps i32 arithmetic and treats loads, global reads, import results and
i64 computations as arbitrary words. This can make a price conservative.
It covers prefixes ending in traps. Validation by WABT and agreement
of this decoder and model with a real engine are assumptions.

A constant `return 0` can be very cheap. This proof cannot establish
useful return, correct publication, memory confinement, invocation
quotas, rejection before reading input or a time bound. A caller needing
those properties needs additional checks. The
[Lorenz frame proofs](../../../Proofs/ReceiveInstructions.lean) give
an example of a stronger source and target contract.

## How to read a proposal

1. [The search](propose.py) cuts paths just after loop openers. It
   guesses bounds and relationships on locals that affect control.
   An incoming path that violates a guess removes it. Filtering repeats
   until the remaining facts are inductive.
2. Starting with inner loops, search for a monotone counter and a rate
   that funds every trip around a cycle. Carry outer counter terms
   into the inner loop. For fixed slopes, solve for the constant at each
   point by taking longest paths to the exit.
3. Each point has a zero-based instruction index `pc`, local `facts` and
   a `bill`. For example, `[126929,[5,-31]]` leaves
   `max(0, 126929 − 31 × local[5])` instructions. A transfer must
   preserve the next facts and pay the path cost plus the full next
   bill. The `depth` field limits proof search between points.
4. [The emitter](emit.py) produces a Lean proposition from numbers and
   fixed syntax. [Lean automation](../../../Lorenz/Wasm/Ceiling/Proof.lean)
   replays [the generic rule](../../../Lorenz/Wasm/Ceiling/Check.lean)
   from entry and each point. The kernel checks the literal decode,
   all arithmetic and [the prefix bound](../../../Lorenz/Wasm/Ceiling/Certificate.lean).
   The driver audits the theorem's axioms. Neither Python, the proposed
   balances nor solver answers are premises of the theorem.

Branching, unsupported instructions, nonlinear loop invariants, large
proofs and solver timeouts can all lead to refusal. A solution establishes
a sufficient budget. It can overestimate what even the most expensive
input uses.

## Recheck the comparison corpus

These witnesses were developed **after** the [frozen experiment](../../review/ceilings/RESULTS.md).
The programs shared narrow [author constraints](../../review/ceilings/holdout/AUTHOR.md)
and [build flags](../../review/suppliers/c.mjs). The C functions used
fixed buffers, no recursion or allocator, no library calls, and no
supplier-defined globals. The build disables unrolling, vectorization
and jump tables. The proofs establish one ceiling per distinct binary
in this set. A separate [length proof](Prices.md) covers three of them.
The original experimental tables still have only test evidence.
The two duplicated binaries account for four submissions.

| Submission | Maximum first argument | Checked instructions | Most seen in the replay |
| --- | ---: | ---: | ---: |
| Payment 1 | 512 | 1,473,902 | 1,084,260 |
| Payment 2 | 512 | 1,868,388 | 1,150,308 |
| Payments 3 and 4 | 512 | 1,072,242 | 554,082 |
| Payment 5 | 512 | 2,592,897 | 601,857 |
| Payment 6 | 512 | 3,373,948 | 599,548 |
| Payment 7 | 512 | 1,075,057 | 552,802 |
| Payment 8 | 512 | 1,074,545 | 552,290 |
| Frame 1 | 4,096 | 126,990 | 126,990 |
| Frame 2 | 4,096 | 127,020 | 127,007 |
| Both warehouses | 9,600 | 5,934,947 | 5,934,947 |

Each payment bound is lower than its paired Lorenz deployment ceiling.
Relative to the largest observations, the Lorenz ceiling is closer on
six seats. The clearest case is payment 6. The C proof reserves 5.63
times the largest measured C cost. The paired Lorenz proof reserves
1.36 times its largest measured cost. Measured maxima are lower bounds
on worst cases. The sample request for payment 7 used just 405 instructions.

One sequential run of all ten generated Lean files took 184 seconds
in total, including loading and kernel checking and excluding solver
search. Individual files took 4.7 to 31.1 seconds. A separate full
`--search --lower` replay took 394 seconds, including rebuild, execution
tests, the fresh search, the axiom checks and the ten failed attempts
to reduce the budgets. These are wall times from individual runs.
They depend on load and the existing build cache.

[One proof per task](../../../Proofs/CeilingExamples.lean) is part of
`lake build` and the repository axiom audit. For all ten proofs,
`replay.py` rebuilds the twelve original images, checks their hashes,
runs the original Node models under the proposed limits, checks the
embedded examples and proves the [saved hints](hints.json) in Lean.
Run these commands from the root.

```sh
python3 -B experiments/compiler/ceilings/replay.py
(cd experiments/compiler/ceilings && python3 -B -m unittest -v test_check test_propose)
```

Add `--search` to repeat the optional solver search and require
identical suggestions. With `--lower` the driver tries one less
instruction at entry while holding all point balances fixed. The
small regression tests also change a loop instruction, omit a point,
weaken the depth allowance and enlarge the input range.

For a separate [engine check](WABT.md), WABT interpreted the original
binaries. Its traces agreed with the Node meter on 144 calls covering
every loop back edge, including 20 calls interrupted by an import.
