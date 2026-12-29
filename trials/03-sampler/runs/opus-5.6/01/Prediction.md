budget 109 30 1
exits left left right
spent 2 4
returned 3 5
last 97,11,29,31,13,3,5
complete no

These figures were worked out by hand from the published interface and guides. Nothing was run.

## Steps, cells and frames

The connect, sample and finish step polynomials are the constants 1, 24 and 1, so no value of `n` changes the step total. The entry terms `s` and `2*s` are not charged again at each call, because the whole pool starts empty.

| Part | Steps | Peak during part | Charged cells after |
| --- | ---: | ---: | ---: |
| Two grants | 2 | 2 | 2 |
| Create the array | 1 | 3 | 3 |
| Push 97 | 4 + 1 = 5 | 6 | 6 |
| Split 3 ticks | 2 + 1 = 3 | 7 | 7 |
| Split 5 energy | 2 + 1 = 3 | 8 | 8 |
| `connect` | 1 | 8 | 8 |
| First `resume` | 24 + 2 = 26 | 18 | 14 |
| Second `resume` | 24 + 2 = 26 | 24 | 20 |
| Third `resume` | 24 + 2 = 26 | 30 | 26 |
| `cancel` (`finish`) | 1 | 26 | 26 |
| Merge energy, then ticks | 2 | 26 | 24 |
| Push the ticks balance | 4 + 1 = 5 | 27 | 27 |
| Push the energy balance | 4 + 1 = 5 | 30 | 30 |
| Drop the log | 1 | 30 | at most 29 |
| Return two accounts | 2 | 30 | 0 |

Steps: 2 + 1 + 5 + 3 + 3 + 1 + 78 + 1 + 2 + 10 + 1 + 2 = **109**.

Growth is 1 for the first push, 3 × 2 for the samples and 2 for the final pushes, giving 9 in all.

**Storage rule.** A `Recorder` always has three fixed cells, and both exits of `sample` hold a `Recorder`. The fixed part therefore cannot grow across a call. The net increase is at most 0 + 3 × 2 = 6 cells, although the temporary peak is 10. The other 4 cells are available again after each call. The prefix rule agrees: after the third sample there are 5 fixed cells and growth 7, so 5 + 3 × 7 = 26. Once the log is dropped, no arrays remain and only the two grant cells are left to return.

**Peak.** The bound of **30** is reached twice: during the third `resume` (20 + 10) and at the final push (27 + 3).

**Frames.** The calls are sequential and each needs one frame, so the maximum is **1**.

**Refusal arms.** These arms cost fewer steps and end with fewer cells than the session arm, so they do not raise either maximum.

## Word arguments and the unsuccessful call

Each literal argument costs one step. The two per call add 6 steps over the session, and they add no cells. Matching the returned choice is free.

The third call is refused but is still charged in full: 24 + 2 steps, a 10-cell peak and a 6-cell net increase. The published ceiling covers both exits, and the portable estimate does not discount a refusal. The refusal spends no ticks or energy and appends no words. A particular provider may use fewer steps for it.

## Outcomes

The grants of 5 and 9 cover the requests of 3 and 5, so both splits succeed. `connect` fixes the job at 3 ticks, 5 energy and data `[97]`.

| Pair | Ticks, energy before | Exit | Ticks, energy after | Data after |
| --- | --- | --- | --- | --- |
| 11,29 | 3, 5 | left | 2, 3 | 97,11,29 |
| 31,13 | 2, 3 | left | 1, 1 | 97,11,29,31,13 |
| 41,43 | 1, 1 | right | 1, 1 | 97,11,29,31,13 |

The first two calls meet the guard `job.ticks >= 1 && job.energy >= 2`, which forces the left exit. The third still has a tick, but its energy is 1, so `ensures job.right when job.energy <= 1` forces the right exit. The paired upper and lower bounds make each balance exact, and the sequence clauses fix the words and their order.

## Conservation

| | Ticks | Energy |
| --- | ---: | ---: |
| Granted | 5 | 9 |
| Kept by the client | 2 | 4 |
| Delegated | 3 | 5 |
| Spent in the session | 2 | 4 |
| Residue from `cancel` | 1 | 1 |
| Returned after merging | 2 + 1 = 3 | 4 + 1 = 5 |

Spent plus returned equals granted for each name: 2 + 3 = 5 and 4 + 5 = 9. The client has no `spend` command, so all the spending happens inside the provider. The final pushes copy the balances 3 and 5 into the log as words and consume no units.

## Releases

The last array is fixed for every compatible provider. `finish` returns the exact data, the client appends 3 and 5, and no provider call follows `drop log`.

The entire release history is not fixed. The interface constrains returned owners, exits and prices, but it makes no promise about private drops. For example, a compatible `sample` could create and drop an empty scratch array within its ceiling while meeting every clause. The history would then contain an extra `[]` before the final log. The public promises therefore prove this array as a suffix of the history, not as the whole of it, so the answer is `no`.
