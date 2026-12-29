budget 109 30 1
exits left left right
spent 2 4
returned 3 5
last 97,11,29,31,13,3,5
complete no

This was worked out by hand from the interface and guides. Nothing has been run.

## Budget

The running cell count applies the storage rule: a statement's net increase is at most the change in fixed cells plus three times its growth.

| Part | Steps | Peak cells | Cells after |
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
| `cancel` | 1 | 26 | 26 |
| Merge energy, then ticks | 2 | 26 | 24 |
| Push ticks balance | 4 + 1 = 5 | 27 | 27 |
| Push energy balance | 4 + 1 = 5 | 30 | 30 |
| Drop the log | 1 | 30 | 2 |
| Return two grants | 2 | 2 | 0 |

The steps are 2 + 1 + 5 + 6 + 1 + 78 + 1 + 2 + 10 + 1 + 2 = **109**. The refusal arms of the splits cost less, so the session arm sets the maximum. The entry terms `s` and `2*s` are paid once for the whole pool, which starts empty, so they add nothing at each call.

**Peak.** A `Recorder` always has three fixed cells, matching the two shares and array header that went into it. Both arms of the `sample` result also have three. Each `sample` can use 10 extra cells while it runs, but has growth 2, so its net increase is at most 0 + 3 × 2 = 6. The third `resume` starts at 20 and reaches **30**. The final push also reaches 30, from 27, so the peak occurs twice.

**Frames.** Calls run one after another and each needs one frame, so the depth is **1**.

**Word arguments.** The two literals cost one step each. That is two steps per `resume` and six in all, on top of the public constant of 24. They need no cells.

**Unsuccessful call.** The third call adds no words and spends no quota, but it still contributes 26 steps, 10 temporary cells and a retained allowance of 6. The portable price covers the declared ceiling and growth on either exit. The provider's actual debit on refusal may be smaller.

## Outcomes

`connect` fixes the starting state exactly: 3 ticks, 5 energy, data `[97]`.

| Pair | Before (ticks, energy) | Clause that decides | Exit | After |
| --- | --- | --- | --- | --- |
| 11,29 | (3, 5) | ticks >= 1 and energy >= 2 | left | (2, 3) |
| 31,13 | (2, 3) | ticks >= 1 and energy >= 2 | left | (1, 1) |
| 41,43 | (1, 1) | energy <= 1 | right | (1, 1) |

The equal upper and lower bounds make each balance exact. The left data clause appends the two arguments in order. The right data clause preserves the sequence. After the third call the data is `[97,11,29,31,13]`, with one tick left over that has too little energy to go with it. `finish` returns those balances and words unchanged.

## Conservation

| Account | Grant | Delegated | Kept back | Residue | Returned | Spent |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Ticks | 5 | 3 | 2 | 1 | 2 + 1 = 3 | 5 - 3 = 2 |
| Energy | 9 | 5 | 4 | 1 | 4 + 1 = 5 | 9 - 5 = 4 |

The provider never receives the two ticks and four energy units kept back. Splits and merges only move units, and every unit is either returned or recorded as spent. The client itself has no `spend`, so the debits of 2 and 4 happen inside the provider's calls. Pushing the merged balances adds 3 and then 5 to the log.

## Release history

The client's `drop log;` is the last array release, because only grant returns follow it. The data clauses and exact balances fix its contents as `[97,11,29,31,13,3,5]` for every conforming provider.

They do not fix the entire history. No clause forbids a procedure from dropping a private array. For example, a compatible `sample` could create an empty array and drop it, for two steps and one temporary cell, provided its whole body stays within the public ceiling. Its results could still meet every promise, while the history gained an earlier `[]`. The public promises therefore prove the final array as a suffix of the history, but not as the only release, so the answer is `no`. For the same reason the client's header makes no `delivers` claim.
