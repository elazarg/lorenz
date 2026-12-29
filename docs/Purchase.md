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

```sh
lake build Proofs.WorkerPrice
lake env lean experiments/review/debits/Debit.lean
python3 -B experiments/review/debits/replay.py
```

See also the [one-gate replacement test](Model.md#what-must-the-caller-have-available)
and [receipt proofs](Lean.md#when-the-continuation-needs-a-refund).
