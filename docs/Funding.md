# When more memory costs more steps

A caller can guarantee at least seven cells of storage. It cannot choose
the exact grant. How many steps and call frames will fund the program
at **every** possible size? What if the caller also needs a particular
result?

## The reading that costs more on retry

[`ingest.lor`](../examples/ingest.lor) starts with a log `[11,23]`, a
pending packet `[42]` and a decoding buffer `[99]`. It tries to append
`31`, then releases the decoding buffer. If the first attempt was
refused it tries once more. Success clears the pending ID.

| Cells | What happens with enough steps | Minimum steps | Fits 50 steps? |
| ---: | --- | ---: | --- |
| 7–8 | Both attempts are refused. The ID stays pending. | 49 | Yes |
| 9–10 | Only the retry succeeds. | 56 | No |
| 11 and up | The first attempt succeeds. | 46 | Yes |

Two frames suffice throughout. With nine cells the retry can acquire
the slot. Filling it and clearing the ID take extra work. With eleven
cells the program skips the retry. A caller that tests seven and eleven
cells would miss the most expensive case.

**Funding a refusal is a valid execution.** At 56 steps a floor of
seven cells guarantees funding. Requiring the log `[11,23,31]` and an
empty pending list raises that floor to nine. With 50 steps the least
floor for delivery is eleven. With 45 there is no such floor.

## Exact funding

Fix a closed, linked program and a storage floor `b`. Suppose the
[profile computation](../Lorenz/Profile.lean) finishes. For each row
`r` write `start(r)` for its first storage size and `D(r)`, `C(r)`,
`F(r)` for the peak steps, cells and call frames. Then
[`Profile.funding_iff`](../Lorenz/Profile.lean) says

```text
Every size s ≥ b admits the run with d steps and f frames
    if and only if
    C(r) ≤ start(r) for every row r
    and d ≥ max D(r)
    and f ≥ max F(r).
```

**Why this works.** Start at `b` and inspect the refused reservations.
The smallest shortfall gives the next size where a refusal could
change. Below that point the same decisions repeat, with identical
resource demand and observations. With no refused reservation the row
extends forever. The [stability lemmas](../Lorenz/Stable.lean) and
[`exact_row` and `complete`](../Lorenz/Profile.lean) justify these
statements. Necessity follows by testing every row start.
For sufficiency, any larger size in that row has the same demands and
at least as many cells.

For a delivery goal, a row fails throughout if it has the wrong
result or exceeds the step or frame limit. In each remaining row,
only sizes below the cell peak fail.
[`Profile.least_storage`](../Lorenz/Require.lean) uses the last
failing size to compute the least sufficient floor, zero when
all sizes pass, or no floor if failures continue forever. Running out
of analysis budget is a separate, inconclusive outcome.

## Replay

From the [download](../README.md#try-it) run

```sh
src=examples/ingest.lor
./lorenz explore "$src" 7
./lorenz require "$src" 56 2
./lorenz require "$src" 56 2 --drops 99 - 11,23,31
./lorenz require "$src" 50 2 --drops 99 - 11,23,31
```

The three minima are 7, 9 and 11. The dash specifies an empty array.
Replacing `50` with `45` reports `no sufficient minimum storage`.

From the source tree, `lake build Proofs.IngestFunding` checks
[`Lorenz.Ingest.exact`](../Proofs/IngestFunding.lean). Lean reads the
example text and proves the funding equivalence for arbitrary step and
frame budgets from seven cells, plus the three delivery answers for
arbitrary storage floors.

The result concerns the [source semantics](Model.md) of a closed
program. The input is fixed. Elapsed time is outside the model.
A caller free to withhold memory needs only one affordable grant. The [C++ comparison](../experiments/review/partition/README.md)
shows why that distinction matters. [Related work](Research.md) also
contains examples of disjoint successful budget ranges.
