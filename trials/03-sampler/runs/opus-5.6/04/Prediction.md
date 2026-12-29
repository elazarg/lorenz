budget 109 30 1
exits left left right
spent 2 4
returned 3 5
last 97,11,29,31,13,3,5
complete no

This prediction was worked out by hand from the published interface and guides. Nothing was run.

## Budget

The whole-pool rule pays the entry terms `s` and `2*s` once for a program that starts empty, so each call contributes only its additive constants. The step polynomials here are constants, so the value of `n` does not change the bill. Total growth is 1 + 3 × 2 + 2 = 9.

| Part | Steps | Peak cells during part | Charged cells after |
| --- | ---: | ---: | ---: |
| Grant Ticks and Energy | 2 | 2 | 2 |
| Create the array | 1 | 3 | 3 |
| Push 97 | 4 + 1 = 5 | 6 | 6 |
| Split 3 ticks | 2 + 1 = 3 | 7 | 7 |
| Split 5 energy | 2 + 1 = 3 | 8 | 8 |
| `connect` | 1 | 8 | 8 |
| First `resume` | 24 + 2 = 26 | 18 | 14 |
| Second `resume` | 24 + 2 = 26 | 24 | 20 |
| Third `resume` | 24 + 2 = 26 | 30 | 26 |
| `cancel` | 1 | 26 | 26 |
| Merge energy, then ticks | 2 | 26 | 24 |
| Push the tick balance | 4 + 1 = 5 | 27 | 27 |
| Push the energy balance | 4 + 1 = 5 | 30 | 30 |
| Drop the log | 1 | 30 | 2 |
| Return both grants | 2 | 2 | 0 |

The steps sum to 2 + 1 + 5 + 6 + 1 + 78 + 1 + 2 + 10 + 1 + 2 = **109**. The refusal arms cost less than the session, so they do not raise any maximum. Matching a tag is free.

**Peak.** Each `sample` may need 10 extra cells while it runs. A Recorder has three fixed cells before and after the call, on either exit. The storage rule therefore limits the net increase to (3 − 3) + 3 × 2 = 6 cells, while the full temporary peak is kept. The third call starts at 20 and reaches **30**. The final balance push also ends at 30, so the peak occurs at two places.

**Frames.** Each public call has a ceiling of one frame. The calls are sequential and reuse it, so the depth is **1**.

**Word arguments.** Each literal costs one expression step. Two per call over three calls add 6 steps. They add no separate cell charge. Storage for the appended words is covered by the method's public growth and cell bound.

**Unsuccessful call.** The third call is still billed at its public ceiling. It contributes 26 steps, a 10-cell temporary allowance and growth of 2, even though it adds no words. Its 6 net charged cells carry forward to the final pushes. An actual provider may do less work.

## Exits

`connect` fixes the starting balances at exactly 3 ticks and 5 energy, with data `[97]`.

| Call | Before (ticks, energy) | Clause that applies | Exit | After | Data after |
| --- | --- | --- | --- | --- | --- |
| (11,29) | 3, 5 | ticks >= 1 and energy >= 2 | left | 2, 3 | 97,11,29 |
| (31,13) | 2, 3 | ticks >= 1 and energy >= 2 | left | 1, 1 | 97,11,29,31,13 |
| (41,43) | 1, 1 | energy <= 1 | right | 1, 1 | 97,11,29,31,13 |

The left clauses give exact debits of one tick and two energy, and they append both arguments in order. The right clauses preserve both balances and the data. The third call fails for lack of energy, although one tick remains.

## Conservation

| Account | Grant | Kept by client | Delegated | Spent | Residue | Returned |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Ticks | 5 | 2 | 3 | 2 | 1 | 2 + 1 = 3 |
| Energy | 9 | 4 | 5 | 4 | 1 | 4 + 1 = 5 |

`finish` returns exactly the job's balances and data. Merging moves units without spending them. Hence 5 = 2 + 3 for ticks and 9 = 4 + 5 for energy. Reading `.balance` copies a number and does not consume the account. The client appends 3 and then 5, which gives `[97,11,29,31,13,3,5]`.

## Release history

The client drops the log after its last procedure call, and only the quota returns follow. That array is therefore the last release for every conforming provider.

The promises do not force it to be the only release. They describe the returned owners, exits, balances and data, and say nothing about private drops. For example, a compatible `sample` could create and drop an empty temporary array within its step and cell ceilings and still meet every clause. The history would then contain an extra `[]` before the final log. The final array is guaranteed, but the entire release history is not, so the answer is `no`.
