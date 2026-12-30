# Fixed implementation and comparison

[Decision rule](DESIGN.md) · [Author materials](holdout/README.md) · [Original pairs](../suppliers/RESULTS.md)

The **primary** method is [the JavaScript interval analysis](analyzer.mjs).
[The independent bit-vector analysis](bitvector/counts.py) is a second
experiment. Its successes never replace a primary refusal, and the
cheaper of two prices never enters the decision. Both check ordinary
Wasm bytes without access to C source, author notes or the grant formula.
This is an experiment on **instruction counts**, with two unverified
implementations. Neither supplies a Lean proof. In particular, an
instruction count alone cannot guarantee useful completion.

## Primary analysis

1. Validate with Node's `WebAssembly.validate` and read the exported
   `run` body again, including its lexical control targets. Reject
   unsupported syntax. Require empty control stacks at statement
   boundaries. Allow direct calls to imports only. Each load, imported
   result and global read can return an arbitrary value. Trapping
   operations may continue abstractly. That still charges their prefixes.
2. Use unsigned 32-bit affine expressions over independent intervals.
   Repeated references to one symbol keep the same value. When a
   calculation would lose precision, use a wider interval or forget
   the value. Restrict endpoints using branch tests, and join alternatives
   by enclosing their values and taking the greater cost. Reject unsafe
   arithmetic in the cost calculation.
3. At a loop, charge the opener once. A backward branch arrives just
   inside the loop. Either iterate the abstract body until no backward
   branch remains possible, or summarize a recognized unit-stride
   counter. The summary requires one possible backward branch, a
   straight-line update and test, no other write to that counter, an
   invariant target and no nested loop.
4. For `x++ != target` take the unsigned distance `R = target - x`
   modulo 2³² on entry. For a countdown take `R = x`. Zero distance
   can mean a full circuit. If zero is possible, execute a single
   abstract iteration and recheck the distance on any returning path.
   Require a positive remaining distance with a small upper bound.
   A taken backward branch decreases it by one. At an arbitrary
   iteration with distance `t`, the cost so far is bounded by the
   entry charge plus `c × (R - t)`, where `c` is the longest path to
   a taken backward branch, inclusive. Forget other modified locals.
   Analyze that iteration for all possible exits and prefixes.
5. Take the largest charge through any instruction, including attempted
   imports, early returns and traps. Reject a result outside `1..2³²-1`.
   Abstract computation limits include 65,536 iterations per explicit
   loop and four million instruction positions per analysis. A limit
   reached during analysis gives no usable bound.

[The driver](analysis.mjs) applies one fixed length policy. For
`N ≤ 512` compute singleton bounds. For larger domains start with
`[0,0], [1,1], [2,3], [4,7], …` through `N`. Bisect an interval when
a loop or cost range remains unproved. All lengths in a successful
interval share the same ceiling. No table counts unless the whole domain
succeeds. A deployment ceiling is the maximum table entry. The host
must enforce the public length range and charge for any re-entry.

## Independent cross-check

Use WABT validation, a different [reader](bitvector/binary.py) and
Z3 4.13.3. At a loop header, introduce a 32-bit count `k` of backward
branches already taken and fresh values for every written local.
Propose relationships between `k`, local values on entry, the length
and invariant locals. Remove every guess a model refutes, first at
entry and then on each possible backward branch. Recompute nested
loop obligations whenever an outer invariant changes.

Check that no backward branch is possible at `k = 65,535` and check
smaller candidate bounds separately, including their first iteration.
Charge each instruction for the product of the limits of enclosing
loops. This can charge both arms of a conditional. The two analyses
need not give identical ceilings. Eight seconds per query and 120
seconds per program are limits. A timeout, unknown result, exception
or failed proof is a refusal. Timings include the analysis process,
validation and producing the table. They exclude compilation and
metered replays. Machine load can affect timings and timeouts.

## Running the comparison

Use the [original versions](../suppliers/PIN.md), including the Lorenz
checker at `18d6b7d`. Set `LORENZ` to its absolute path. For the
independent check, make `z3-solver==4.13.3.0` available to Python.
Run these commands here.

```sh
sha256sum -c TASK.sha256
(cd ../suppliers && sha256sum -c TASK.sha256 && sha256sum -c SUBMISSIONS.sha256)
node controls.mjs
node score.mjs primary control
node controls.mjs bitvector
node score.mjs bitvector control
```

After freezing the new entries, replay them and all eight original
pairs in order.

```sh
sha256sum -c SUBMISSIONS.sha256
node score.mjs primary score
node score.mjs bitvector score
```

Add `TABLES=1` before either scoring command to emit all table entries.
Otherwise the records retain selected prices and the SHA-256 of the
JSON array. Use a new instance per program and keep its dirty memory
across requests. For each payment pair, compare the new replay with
the original measured counts and recertify the standalone Lorenz
guest for every length. Also report comparisons on just the even
lengths, since odd lengths always signal incomplete payments.

At a refusal the driver still tests the program with the old external
payment limit or a fresh-task test limit of 2³²−1. These runs carry no
price credit. Fresh entries must pass manual eligibility screening
and the independent model on the bare guest. Meter disagreements
halt the experiment. Review any failure before interpreting coverage.

## Separation of authors and scoring

Give each of four new AI sessions a separate kit, fifteen minutes and
no access to the checker, scoring files, repository, other sessions
or network. Isolation is by instruction. Preserve the first draft,
final submission and author note without repairs. Score the final
attempt. Hash and commit all four submissions before scoring any
program. Equal programs still count as submitted seats. Report
duplicate binaries separately. No human usability or demand follows
from these trials.
