# What does a caller buy?

When `send` returns, either the new message is in the log and one
`Calls` credit has been spent, or the caller has the intact worker
back. Both outcomes take steps. The caller may need a decision *and*
enough left to act on it.

The [original question](https://github.com/elazarg/lorenz/blob/704ef7f464497197b4923171c3b99f76486282a9/experimental/CAREFULLY_INVESTIGATE.md)
distinguished four quantities. Funding admits the call. Cost measures
its actual usage. Price is a promise about how much the caller gives
up for a particular result. Value depends on what the caller can do
next. A client can specify the first three without assigning a number
to the last. There is no independent account earning the spread between
a quote and the cost.

## Two different balances

The [worker](../examples/quotas/worker.lorlib) owns the quota and log.
Its [public outcome theorem](../Proofs/Worker.lean) derives the exact
quota payment from the declared facts and conservation. It applies to
every conforming provider. The [step theorem](../Proofs/WorkerPrice.lean)
is specific to the original implementation. Let `n` be the number of
messages already logged. All numbers below include dispatch.

| Result | Required step peak | Net step debit | Steps left from `n + 9` |
| --- | ---: | ---: | ---: |
| No Calls credit | 3 | 3 | `n + 6` |
| Refused resize | `n + 7` | 7 | `n + 2` |
| Delivery in spare room | 9 | 9 | `n` |
| Delivery after growth | `n + 9` | `n + 9` | 0 |

A positive quota needs one free cell for the live fee, even on
refusal. A full 12-word log needs 24 additional cells to grow. With
24 free cells at entry, the fee leaves 23 and the resize is refused.
With 25 it can succeed. At the same 21-step grant the two cases leave
14 and zero steps. A caller counting on 14 steps after *either* result
would overdraw. Funding the refused call with seven steps would also
fail because the copy gate is tested before it returns the unused work.

Suppose a backup needs 14 steps only after refusal. The delivery path
needs 21 steps and no reserve. The refusal path needs `max(19, 7 + 14)`.
One grant of 21 therefore covers both. Reserving 14 on either path
would require 35. [The worker proof](../Proofs/WorkerFunding.lean)
checks the step calculation against the original provider. The
[general rule](Model.md#when-the-reserve-depends-on-the-result)
characterizes exactly which changes preserve every such budget.

## A provider swap that changes the answer

The [experiment](../experiments/review/debits/) has no named quotas.
The caller asks `offer` to append 17. If it declines, the caller
computes and appends the value. Both providers declare the same
ordinary ceiling and data guarantees. One computes a temporary on
refusal. The empty-input measurements are

| Whole client | Ready | Refused | Portable ceiling |
| --- | ---: | ---: | ---: |
| Fast | 19 | 19 | 34 |
| Slow | 19 | 30 | 34 |

Both publish exactly `[17]`. Both pass ordinary compatibility. A
21-step deployment survives only the fast refusal. Relinking and
checking the deployment catches the failure. A portable *caller*
needs an additional promise to know this before choosing a provider.

The [Lean control](../experiments/review/debits/Debit.lean) proves that
the fast implementation charges at most three on refusal and that the
slow one violates the promise. It uses the same result and charge,
including dispatch, throughout. The fallback can then use 13 of the
16 steps allowed at this boundary. An argument and the wrapper's own
dispatch add two. Pool setup, another argument and publication add three.

The quantity bounded here is `net steps + φ(output) − φ(input)`.
[Potential](../Lorenz/Potential.lean) is an allowance carried by the
proof for future operations on a buffer. It cancels when one call's
output becomes the next call's input. On this refusal the original
buffer is returned, so the two terms are equal. On growth or release
they can differ. Treating a reduction in potential as fresh spendable
quota would break the accounting.

## Spending the refund through an interface

The [source checker](../Lorenz/StepPricing.lean) now accepts
`on out.right debit <= 3` on the fast provider. Keeping both ordinary
bills fixed, give `attempt` a budget of `s + 18`. The checker can prove
the 21-step deployment and its publication for every conforming
replacement. With no refusal clause it cannot prove that budget.
The slow provider fails the three-step promise. Publishing four on
the fast provider is truthful, but too weak for this client.

The [worker](../examples/quotas/worker.lorlib) publishes
`on job.right debit <= 7`. The [failover wrapper](../examples/quotas/failover.lorlib)
tries the backup only after refusal. Each attempt has one argument
step. Its public bill falls from `s + 25` to `s + 21` at combined input
length `s`. It also promises a debit of at most 13 on primary delivery.
The public price covers all inputs, including when neither worker can
deliver. The checker proves the refusal bound for every balance, even
when the hypothetical peak exceeds the available cells. Actual
admission still checks every gate.

A [stronger Lean proof](../Proofs/Failover.lean) uses the exact
worker law. Given a full primary of length `n ≥ 8`, a backup with
credit and spare room, and at least one free cell, `n + 11` steps
and two frames guarantee **one delivery and exactly one payment**.
The other worker is unchanged. The caller need not predict which
log will get the message. With positive credit, redirection costs
`max(n + 9, 19)` at peak and 19 net. At length 7, the primary's
usual 18-step budget is one short. At length 8 it suffices. This
stronger claim needs the worker law as well as the source interface.

```sh
lake build lorenz Proofs.Failover
python3 -B tests/debits.py
lake env lean experiments/review/debits/Debit.lean
python3 -B experiments/review/debits/replay.py
```

See also the [one-gate replacement test](Model.md#what-must-the-caller-have-available)
and [receipt proofs](Lean.md#when-the-continuation-needs-a-refund).
