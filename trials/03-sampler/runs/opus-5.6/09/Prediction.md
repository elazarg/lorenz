budget 109 30 1
exits left left right
spent 2 4
returned 3 5
last 97,11,29,31,13,3,5
complete no

These figures were worked out by hand from the published interface and guides. Nothing was run.

## Budget

The pool starts empty, so the entry terms `s` and `2*s` contribute nothing. Each call adds only its public constant, its growth and its argument expressions. The step polynomials here are constants, so the value of `n` does not change the price.

The table follows the path where both splits succeed, which is the more expensive path.

| Part | Steps | Total steps | Peak cells during part | Charged cells after |
| --- | ---: | ---: | ---: | ---: |
| Grant Ticks and Energy | 2 | 2 | 2 | 2 |
| Create the array | 1 | 3 | 3 | 3 |
| Push literal 97 | 4 + 1 = 5 | 8 | 6 | 6 |
| Split off 3 ticks | 2 + 1 = 3 | 11 | 7 | 7 |
| Split off 5 energy | 2 + 1 = 3 | 14 | 8 | 8 |
| `connect` | 1 | 15 | 8 | 8 |
| First `resume` | 24 + 2 = 26 | 41 | 8 + 10 = 18 | 14 |
| Second `resume` | 26 | 67 | 14 + 10 = 24 | 20 |
| Third `resume` | 26 | 93 | 20 + 10 = 30 | 26 |
| `cancel` (`finish`) | 1 | 94 | 26 | 26 |
| Merge energy, then ticks | 2 | 96 | 26 | 24 |
| Push the tick balance | 4 + 1 = 5 | 101 | 27 | 27 |
| Push the energy balance | 4 + 1 = 5 | 106 | 30 | 30 |
| Drop the log | 1 | 107 | 30 | 29 |
| Return both grants | 2 | 109 | 29 | 27 |

The last cell figures are only the running charge. The fixed-storage rule brings it to zero once no owners remain. This does not affect the peak.

**Net cells per sample.** `Recorder` has three fixed cells, and both arms of the result are a `Recorder`. The fixed storage is therefore the same before and after a call. With growth 2, the net increase is at most 3 × 2 = 6 cells, although the temporary allowance is 10. Four of the ten cells can be reused each time.

**Where the peak occurs.** The 30-cell peak is reached twice. It first occurs during the third `resume` (20 + 10), and again after the final balance push (24 + 3 + 3).

**Refusal arms.** The inner refusal arm costs one merge and the outer one costs nothing. Both are cheaper than the session in steps, cells and frames, so they do not raise the maximum. Matching a tag is free.

**Frames.** The calls are sequential and each has a public ceiling of one frame, so they reuse it. The depth is 1.

**Word arguments.** Each `resume` evaluates two literals at one step each. This adds 2 steps per call and 6 in total, on top of the 3 × 24 in the public price. The arguments add no separate cell charge.

**The unsuccessful call.** The third call is priced exactly like the others: 26 steps, a 10-cell temporary allowance and growth 2. The estimate uses the method's public ceiling, whichever exit is taken. The growth bound for the pool is therefore 1 + 6 + 2 = 9, although the final log has only seven words. A particular provider may refuse more cheaply, but the portable estimate cannot assume that.

## Outcomes

The two grants cover the requests for 3 and 5, so both splits succeed. The `connect` equalities start the recorder with 3 ticks, 5 energy and data `[97]`.

| Pair | Balances before | Clause that decides the exit | Exit | Balances after | Data after |
| --- | --- | --- | --- | --- | --- |
| 11,29 | 3 ticks, 5 energy | ticks >= 1 and energy >= 2 | left | 2, 3 | 97,11,29 |
| 31,13 | 2 ticks, 3 energy | ticks >= 1 and energy >= 2 | left | 1, 1 | 97,11,29,31,13 |
| 41,43 | 1 tick, 1 energy | energy <= 1 | right | 1, 1 | unchanged |

On the left exit, the clauses fix the exact debits and append `[x,y]` in order. On the right exit, they preserve both balances and the data. The third call is refused for lack of energy even though a tick remains. These clauses apply at every storage size, so an admitted run cannot take a different exit because of storage.

## Conservation

| Resource | Granted | Kept by client | Delegated | Spent | Residue from `cancel` | Returned |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Ticks | 5 | 2 | 3 | 2 | 1 | 2 + 1 = 3 |
| Energy | 9 | 4 | 5 | 4 | 1 | 4 + 1 = 5 |

`finish` promises that both residues equal the recorder's balances and that the returned array equals its data. For each name, input units equal output units plus spending, so the spending is exactly 2 ticks and 4 energy for every compatible provider. Reading `.balance` copies a number and spends nothing. The two pushes append 3 and then 5, giving `[97,11,29,31,13,3,5]`.

## Why the release history is not forced

The client drops the log after its last provider call, and only the grant returns follow. That array is therefore the last release for every compatible provider.

The public promises describe exits, balances and returned data. They do not forbid private releases. A compatible provider could create and drop an empty temporary array inside `sample`, within its published price, and still satisfy every clause. The full history would then have an extra `[]` before the log. The final array is guaranteed as a suffix of the history, but not as the entire history, so the answer is `no`.
