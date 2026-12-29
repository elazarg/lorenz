# A binary can discharge a Lorenz obligation

The [plan](PLAN.md) asked whether the compiler could help the checker
and whether a cheaper program could preserve a resource-sensitive
history. Both happened. One hand-written implementation also exposed
an omission in the search. After correcting it, 23 of 50 shipped pools
got a lower instruction ceiling.

The experiment covers closed pools with three runtime allowances and
pure word functions with runtime arguments. The target is the restricted
WebAssembly described in the [compiler guide](../../docs/Compiler.md).
The separate [LLVM experiment](../../docs/LLVM.md) submits implementations
from another optimizer.

## What decides a claim

In [fields.lorlib](../../examples/compiler/fields.lorlib), `lane` claims that
`(x & 12) | (x & 7)` is at most 15. The precompiler checker reported
4,294,967,295. Even summing the two masks yields 19. The optimizer
offered `x & 15`. Lorenz reconstructed that computation from 41 bytes,
proved equality for all input words and used its range to publish 15.
The caller then established 16 after adding one. Changing the first
claim to 14 failed. The source still costs 12 Lorenz steps.

There is a circularity control in [the CLI tests](../../tests/wasm.py).
Delete both range clauses. The simple lowering misses a request for
15, reporting 19, while the optimized one meets it. Remove only the
callee's clause and its caller fails. The public proof cannot use a
private implementation to recover a missing promise.

The answer for the [ingest pool](../../examples/ingest.lor) depends on
all three inputs. At two frames, the sampled Lorenz traces and all four
compiled versions agreed.

| Cells | 50 steps | 56 steps | Trace on the funded path |
| ---: | --- | --- | --- |
| 7 | admitted | admitted | Both reservations refuse, packet 42 stays pending |
| 9 | denied | admitted | Two cells short, release the decoder, then retry and deliver |
| 11 | admitted | admitted | Deliver on the first attempt |

At 9 and 11 cells the last array is `[11,23,31]` in both runs.
Their charges differ by ten Lorenz steps, and only one trace records a
retry. Comparing the last array alone would miss both differences.

## Costs and tradeoffs

Each executed instruction costs one unit, including local writes, `if`,
`select` and `return`. Delimiters `else` and `end` are free. The stack
column counts live i32 operands, control counts active conditional labels,
and locals include arguments. Bytes cover the complete module. Fixed
memory pages each hold 65,536 bytes.

| Program and selection | Ops | Stack | Control | Locals | Bytes | Pages |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| ingest, linear | 22 | 2 | 5 | 3 | 239 | 1 |
| ingest, default | 18 | 3 | 2 | 3 | 197 | 1 |
| ingest, `--ops 18 --stack 2` | 18 | 2 | 3 | 3 | 202 | 1 |
| ingest, `--control 0` | 33 | 4 | 0 | 3 | 188 | 1 |
| pairScore, simple | 3,960 | 4 | 1 | 705 | 10,597 | 0 |
| pairScore, default | 244 | 3 | 11 | 38 | 750 | 0 |
| pairScore, `--min bytes` | 356 | 6 | 0 | 38 | 630 | 0 |
| 34 storage intervals, linear | 138 | 2 | 34 | 3 | 12,957 | 1 |
| 34 storage intervals, balanced | 30 | 3 | 6 | 3 | 12,786 | 1 |

For ingest, decreasing the stack cap from three to two changes the
chosen binary while preserving 18 operations. Also requiring control
depth two makes the request fail. A cap of 17 operations alone fails
too. These misses concern the searched alternatives. There is no proof
of a global minimum. The 34-interval case takes 32 fresh arrays and tries
one reservation on each, with widths increasing from one through 32.
This exercises the fallback for tables with more than 16 entries.

Across the 50 pools, default search reduced the operation ceiling on 41
and tied on nine. The sum of the individual ceilings fell from 996 to 794.
Control depth fell in all 50, but 29 used a deeper operand stack.
Module size fell from 275,885 to 274,371 bytes in aggregate. The receipts
can dominate storage. For example, `quotas/priority.lor` still needs two
pages and 83,547 module bytes to answer in ten operations. The totals
weight each program once. They give no estimate of workload frequency,
elapsed time, JIT behavior or native stack use.

## A counterexample changed the optimizer

Consider `pool { word x = 3; drop x; }`. It needs one cell. The first
optimizer compared the cell argument with one before branching.
WebAssembly `if` already treats zero as false and all other values as
true. Feeding it the argument directly saved two operations, from ten to
eight. This shortcut also works for `select`. A multiplication by an
arbitrary nonzero argument would corrupt the receipt address.

The hand-written [test module](study.py) makes a further distinction.
In the zero-cell arm it tests the same argument again. A nonzero answer
there would enter an expensive arm and divide by zero. Scanning the
instructions without the input facts gives a ceiling of 12 operations
and four operands. The validator uses the source partition to rule that
arm out and certifies eight operations and two operands. Both maxima
were observed. Inverting the second test makes the trap reachable and
validation fails.

The [search](../../Lorenz/Wasm/Dispatch.lean) now includes the zero test
where appropriate. Relative to the first optimizer, the new default
reduced 23 pool ceilings by two operations each and left 27 unchanged.
The sum fell from 840 to 794. This cost an extra conditional level in
23 pools and 45 additional bytes in aggregate. Selection still supports
an explicit control or byte cap.

## What the independent tests established

At the [example set](../../examples) in revision `98d3764` the replay
covered 143 module selections and 17,215 invocations, including 1,488
denials. Some selections can have identical bytes.

| Group | Selections | Invocations | Denied |
| --- | ---: | ---: | ---: |
| 50 shipped pools, two modes plus two more for ingest | 102 | 2,002 | 1,364 |
| 16 word helpers, two modes plus one more for pairScore | 33 | 14,981 | 0 |
| Provider substitutions | 4 | 42 | 20 |
| One-cell gate | 2 | 48 | 32 |
| Long table | 2 | 142 | 72 |

[The replay](study.py) checks each compiled file independently with
`lorenz certify`. [The Python machine](machine.py) reads WABT's disassembly,
pairs the control delimiters, and executes the instructions on an explicit
stack. It counts operations and records peak operands and labels along
the actual path. A separate pass bounds costs with either arm possible.
For every module and dimension, the largest observed value was at most
the certified bound, which was at most the structural ceiling. Every
certified peak had a witness in the final sample. Different dimensions
can have different witnesses. The unreachable arm was the only structural
overestimate in this run.

Every raw i32 matched Node. Every rendered receipt or denial matched
`lorenz trace`, and each open word result matched a Python arithmetic oracle.
Pool cases cover endpoints of the intervals in `lorenz explore`, the step and
frame thresholds and their failing neighbors, zero and the maximum word.
This sampling depends on Lorenz's partition. The [Lean proofs](../../Lorenz/Wasm/Validate.lean)
separately cover the entire unsigned input space in the decoded model.
The tests cannot prove the correspondence between that model and
external engines.

Word cases use a 16-value boundary set, its Cartesian square for two
arguments, and 256 generated tuples per helper with seed 20261229.
This initially missed a peak. The largest word seen for `score` took
118 operations, four below the certificate. Trying 1,000,000,000 reaches
122. Its decimal representation is long enough to traverse all ten
positions but its digit sum is below 15. The replay includes that case
and the corresponding pair, which takes 244 operations.

The negative controls distinguish several kinds of failure.

* Both booking providers pass the [publish client](../../examples/batch/publish.lor)
  with the same header. At seven cells they reserve widths three and two
  in opposite orders and release identical arrays. The old bytes fail
  validation after substitution. The validator first encounters a varying
  pointer in a new input region, so this particular rejection is inconclusive.
* Two other providers spend three of five tokens in amounts one then two
  or two then one. Even the full `explore` output is identical. The old
  binary fails on the changed event sequence.
* Making a trap reachable, changing the third parameter to i64, altering
  the step debit, and adding a hidden cell refund all fail separately.
  The refund is invisible in the rendered trace. Missing quota grants
  also fail. A compact call tree requesting 65,536 pushes exhausts checker
  work and leaves no output artifact.
* The [CLI regression suite](../../tests/wasm.py) additionally changes a
  shift guard and a stored word, truncates modules, appends trailing data
  and reduces the allowed bill by one on each target axis.

## Reproduce

Run from the repository root with the pinned Lean toolchain, Python
3.10 or newer, Node and WABT. The run used Python 3.14.4, Node 22.22.1
and WABT 1.0.36. The CSV includes every selection, its certified bill,
observed peaks and structural ceilings. As the corpus grows or search
changes, the totals may change.

```sh
lake build
python3 -B experiments/compiler/study.py
python3 -B experiments/compiler/study.py --csv
python3 -B tests/wasm.py --all
lake test
lake env lean tests/Audit.lean
```

The optional history comparison checks that all 50 pool `check`
outputs match the precompiler checker and that it rejects the true
`lane` bound. It also compares pool bills against the optimizer before
the one-unit change. These builds can be kept outside the working tree.

```sh
previous=$(mktemp -d)
earlier=$(mktemp -d)
git archive 4db0ea7 | tar -x -C "$previous"
git archive 8b5861b | tar -x -C "$earlier"
(cd "$previous" && lake build lorenz)
(cd "$earlier" && lake build lorenz)
python3 -B experiments/compiler/study.py \
  --previous "$previous/.lake/build/bin/lorenz" --earlier "$earlier/.lake/build/bin/lorenz"
```
