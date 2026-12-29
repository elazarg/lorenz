budget 109 30 1
exits left left right
spent 2 4
returned 3 5
last 97,11,29,31,13,3,5
complete no

These figures were worked out by hand from the interface and guides. Nothing was run.

## Steps, cells and frames

The pool starts empty, so the entry terms `s` and `2*s` contribute zero. Each call adds only its public constants.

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
| `cancel` | 1 | 26 | 26 |
| Merge energy, then ticks | 2 | 26 | 24 |
| Push the ticks balance | 4 + 1 = 5 | 27 | 27 |
| Push the energy balance | 4 + 1 = 5 | 30 | 30 |
| Drop the log | 1 | 30 | 2 |
| Return two grants | 2 | 2 | 0 |

Steps: 2 + 1 + 5 + 3 + 3 + 1 + 78 + 1 + 2 + 10 + 1 + 2 = **109**.

Growth is 1 for the first push, 3 × 2 for the samples and 2 for the final pushes, so the whole-pool `n` is at most 9. No public step polynomial here contains an `n` term, so this bound does not change the step count.

**Cells after a sample.** A `Recorder` always occupies three fixed cells, on either exit. A sample therefore has no net fixed increase and a growth of two, so it can retain at most 3 × 2 = 6 charged cells. The other four of its ten extra cells are available again afterward.

**Peak.** The bound of **30** is reached twice:

- during the third `resume`, at 20 + 10
- at the last push, at 24 + 3 + 3

Dropping the log leaves no array, so only the two grant cells remain charged.

**Refusal arms.** The split refusal arms cost fewer steps and end with fewer charged cells than the session arm. They do not raise any maximum. Matching a tag is free.

**Frames.** The calls are sequential, each needs one frame and each returns it. The maximum is **1**.

## Word arguments and the unsuccessful call

Each `resume` evaluates two literals at one step each, in addition to the public 24 steps. That makes 6 argument steps in total. The Recorder argument adds no expression cost.

The third call refuses, but it is still a call. The portable bill includes its full 26 steps, its ten-cell temporary allowance, its frame and its declared growth of two. The public price covers both exits and gives no discount for a refusal. A linked provider may actually use less. The refusal spends no Ticks or Energy and adds no words.

## Outcomes from the clauses

`connect` fixes the initial state exactly at 3 ticks, 5 energy, count 1 and data `[97]`.

| Pair | Ticks, energy before | Deciding clause | Exit | Ticks, energy after | Data after |
| --- | --- | --- | --- | --- | --- |
| (11,29) | 3, 5 | ticks >= 1 and energy >= 2 | left | 2, 3 | 97,11,29 |
| (31,13) | 2, 3 | ticks >= 1 and energy >= 2 | left | 1, 1 | 97,11,29,31,13 |
| (41,43) | 1, 1 | energy <= 1 | right | 1, 1 | unchanged |

One tick remains before the third call, so energy is what forces the refusal. The balance equalities make every state exact, so these exits hold for every conforming provider.

## Conservation of the grants

Both splits succeed because 5 >= 3 and 9 >= 5. The client keeps 2 ticks and 4 energy outside the session. `finish` returns exactly 1 tick and 1 energy.

| Resource | Granted | Kept | Delegated | Residue | Returned | Spent |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Ticks | 5 | 2 | 3 | 1 | 2 + 1 = 3 | 2 |
| Energy | 9 | 4 | 5 | 1 | 4 + 1 = 5 | 4 |

For each resource, returned plus spent equals the grant: 3 + 2 = 5 and 5 + 4 = 9. Reading `.balance` copies a number and spends nothing.

## Last release and complete history

`finish` returns a log whose contents equal the final data, `[97,11,29,31,13]`. The client appends the whole account balances, 3 and then 5, and drops the log. No provider call follows, so the last release is `[97,11,29,31,13,3,5]` for every compatible provider.

The entire history is not forced. The interface constrains the returned owners and the resource ceilings, but says nothing about arrays dropped inside a procedure. A conforming `sample` could create and drop an empty private array within its allowance and still meet every clause. The history would then contain `[]` before the final log. Another conforming provider could release no private arrays, leaving the final log as the only release. The public promises therefore prove the last array but not the full list, and the answer is `no`.
