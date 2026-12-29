budget 109 30 1
exits left left right
spent 2 4
returned 3 5
last 97,11,29,31,13,3,5
complete no

## Portable estimate

The entry terms `s` and `2*s` are paid once for the whole pool, which starts
empty, so each call contributes only its additive constants.

| Part | Steps | Peak cells during part | Charged cells after part |
| --- | ---: | ---: | ---: |
| Two grants | 2 | 2 | 2 |
| Create the array | 1 | 3 | 3 |
| Push 97 | 4 + 1 = 5 | 6 | 6 |
| Split three ticks | 2 + 1 = 3 | 7 | 7 |
| Split five energy units | 2 + 1 = 3 | 8 | 8 |
| `connect` | 1 | 8 | 8 |
| First `resume` | 24 + 2 = 26 | 18 | 14 |
| Second `resume` | 24 + 2 = 26 | 24 | 20 |
| Third `resume` | 24 + 2 = 26 | 30 | 26 |
| `cancel` | 1 | 26 | 26 |
| Merge energy, then ticks | 2 | 26 | 24 |
| Push the ticks balance | 4 + 1 = 5 | 27 | 27 |
| Push the energy balance | 4 + 1 = 5 | 30 | 30 |
| Drop the log | 1 | 30 | 2 |
| Return two grants | 2 | 2 | 0 |

Steps: 2 + 1 + 5 + 3 + 3 + 1 + 78 + 1 + 2 + 10 + 1 + 2 = **109**.
The refusal arms cost less than the session, so they do not raise any maximum.
Matching a tag is free.

**Cells and peak.** `Recorder` always has three fixed cells, the same as the two
shares and the array header it replaces. Each `sample` can need ten extra
cells while it runs. Its net increase is limited to three times its growth,
or 3 * 2 = 6, because the fixed storage is the same before and after.
The third `resume` therefore starts at 20 and first reaches the peak of
20 + 10 = **30**. The final push reaches 30 again, from 27.

As a check, after the last push there are three fixed cells and a total growth
of 1 + 6 + 2 = 9, giving 3 + 3 * 9 = 30.

**Frames.** The calls are sequential and each needs at most one frame, which it
returns on exit. The maximum is **1**.

**Word arguments.** The public price of `sample` includes dispatch and its body,
but not the caller's argument expressions. Two literals add two steps per call,
or six in total. The words are copies and add no owner cells. The growth of
two already covers appending them.

**Unsuccessful call.** The third call still contributes 26 steps, ten temporary
cells, one frame and growth of two to the estimate. The public price covers
either exit and gives no discount for a refusal. That call spends no quota and
appends no words. A selected provider may use fewer steps and cells.

## Exits and data

`connect` fixes the starting balances at (3, 5) and preserves `[97]`.

| Call | Ticks, energy before | Clause that applies | Exit | Ticks, energy after | Data after |
| --- | --- | --- | --- | --- | --- |
| (11,29) | 3, 5 | ticks >= 1 and energy >= 2 | left | 2, 3 | 97,11,29 |
| (31,13) | 2, 3 | ticks >= 1 and energy >= 2 | left | 1, 1 | 97,11,29,31,13 |
| (41,43) | 1, 1 | energy <= 1 | right | 1, 1 | 97,11,29,31,13 |

The upper and lower bounds on each balance agree, so these amounts are exact.
The `data` clauses fix the words and their order. On the third call one tick is
left, but the energy shortage alone forces refusal. The right-exit clauses
preserve both balances and the data.

## Conservation

| Account | Grant | Kept by client | Delegated | Spent | Residue | Returned |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Ticks | 5 | 2 | 3 | 2 | 1 | 2 + 1 = 3 |
| Energy | 9 | 4 | 5 | 4 | 1 | 4 + 1 = 5 |

Both splits succeed because 3 <= 5 and 5 <= 9. `finish` returns the exact
residues and the log. After the merges, 5 = 2 + 3 and 9 = 4 + 5. The client then
appends 3 and 5 and drops `[97,11,29,31,13,3,5]`. No procedure runs after that
drop, so this is the last array released for every compatible provider.

## Why the full history is not forced

The clauses describe returned owners. They do not forbid a procedure from
creating and dropping a private array. For example, `sample` could run
`array scratch; drop scratch;` within its public ceilings and still return a
recorder meeting every clause. The history would then include an empty array
before the same final log. A provider without such temporaries would release
only the final log. Both are compatible, so the promises force the last array
but not the entire release history, and the answer is `no`.
