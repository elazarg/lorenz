budget 109 30 1
exits left left right
spent 2 4
returned 3 5
last 97,11,29,31,13,3,5
complete no

These figures were worked out by hand from the packet. No tool was run.

## Steps, cells and frames

The pool starts empty, so the `s` and `2*s` entry terms contribute nothing. Each call contributes only its additive constants. The table follows the successful arm of both splits, which is the more expensive one.

| Part | Steps | Peak during part | Charged cells after |
| --- | ---: | ---: | ---: |
| Grant ticks and energy | 2 | 2 | 2 |
| Create the log | 1 | 3 | 3 |
| Push 97 | 4 + 1 = 5 | 6 | 6 |
| Split three ticks | 2 + 1 = 3 | 7 | 7 |
| Split five energy | 2 + 1 = 3 | 8 | 8 |
| `connect` | 1 | 8 | 8 |
| First `sample` | 24 + 2 = 26 | 18 | 14 |
| Second `sample` | 24 + 2 = 26 | 24 | 20 |
| Third `sample` | 24 + 2 = 26 | 30 | 26 |
| `finish` through `cancel` | 1 | 26 | 26 |
| Merge energy, then ticks | 2 | 26 | 24 |
| Push the ticks balance | 4 + 1 = 5 | 27 | 27 |
| Push the energy balance | 4 + 1 = 5 | 30 | 30 |
| Drop the log | 1 | 30 | 2 |
| Return both grants | 2 | 2 | 0 |

The steps sum to 2 + 1 + 5 + 3 + 3 + 1 + 78 + 1 + 2 + 10 + 1 + 2 = **109**. The matches are free. The refusal arms cost at most one merge, so they do not raise the maximum.

Growth is 1 for the first push, 3 × 2 for the samples and 2 for the final pushes, so the whole-pool `n` is 9. No step polynomial here uses `n`, so tighter local sizes would not change the step count.

**Cell peak.** A `Recorder` has exactly three fixed cells, and both arms of the sample result are recorders. The fixed storage is therefore unchanged by a sample. Its net charge is at most 3 × 2 = 6 cells, although its temporary peak is 10. The three samples start at 8, 14 and 20 cells and peak at 18, 24 and 30. The peak of **30** is first reached during the third sample. The last balance push reaches 30 again, from 27 + 3.

**Frames.** Every call uses one frame and returns it before the next call, so the depth is **1**.

**Word arguments.** Each sample has two literal arguments at one step each. They add six steps in total and no cells of their own.

**The unsuccessful call.** The third sample is still billed at the full public ceiling: 24 steps, two argument steps, ten temporary cells and growth of two. The portable price has no discount for a refusal. The refusal spends no quota and adds no words. A particular provider may do less work on it.

## Outcomes

`connect` fixes the initial state exactly: 3 ticks, 5 energy and data `[97]`.

| Request | Ticks, energy before | Clause that applies | Exit | Ticks, energy after | Data after |
| --- | --- | --- | --- | --- | --- |
| (11,29) | 3, 5 | ticks >= 1 and energy >= 2 | left | 2, 3 | `[97,11,29]` |
| (31,13) | 2, 3 | ticks >= 1 and energy >= 2 | left | 1, 1 | `[97,11,29,31,13]` |
| (41,43) | 1, 1 | energy <= 1 | right | 1, 1 | unchanged |

The third request still has a tick available. Energy is what runs out. The paired upper and lower bounds make each balance exact, and the sequence clauses fix the words and their order.

## Conservation

| Grant | Initial | Delegated | Kept by client | Residue from `finish` | Returned | Spent |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Ticks | 5 | 3 | 2 | 1 | 2 + 1 = 3 | 2 |
| Energy | 9 | 5 | 4 | 1 | 4 + 1 = 5 | 4 |

Input units equal output units plus spend events, so 5 = 3 + 2 and 9 = 5 + 4. The client never spends a share itself, so all the spending happens inside the provider. Reading `.balance` copies a number and moves no units.

`finish` returns the recorder's data exactly. The client then appends 3 and 5 and drops `[97,11,29,31,13,3,5]`. No provider call follows that drop, so this is the last array released for every conforming provider.

## Why the history is not complete

The interface constrains returned owners, exits, balances and data. It says nothing about arrays a provider creates and drops privately. For example, a compatible `sample` could create an empty temporary array and drop it within its public price, while still meeting every clause. The release history would then hold an extra `[]` before the final log. Another provider could release nothing privately. The public promises therefore force the last array, but they do not force it to be the entire history.
