budget 109 30 1
exits left left right
spent 2 4
returned 3 5
last 97,11,29,31,13,3,5
complete no

## Portable estimate

This is a hand calculation from the published interface. No tool was run on
the client.

Growth is 1 for the first push, 0 for `connect`, 2 for each of three
resumes, 0 for `cancel` and 1 for each of the two final pushes. The total is
n = 9. All three public step polynomials are constants (1, 24 and 1), so
neither n nor a tighter local size changes the step total.

| Part | Steps | Peak cells during part | Charged cells after part |
| --- | ---: | ---: | ---: |
| Two initial grants | 2 | 2 | 2 |
| Create the array | 1 | 3 | 3 |
| Push 97 | 4 + 1 = 5 | 6 | 6 |
| Split three ticks | 2 + 1 = 3 | 7 | 7 |
| Split five energy | 2 + 1 = 3 | 8 | 8 |
| `connect` | 1 | 8 | 8 |
| Resume (11,29) | 24 + 2 = 26 | 18 | 14 |
| Resume (31,13) | 24 + 2 = 26 | 24 | 20 |
| Resume (41,43) | 24 + 2 = 26 | 30 | 26 |
| `cancel` | 1 | 26 | 26 |
| Merge energy, then ticks | 2 | 26 | 24 |
| Push the ticks balance | 4 + 1 = 5 | 27 | 27 |
| Push the energy balance | 4 + 1 = 5 | 30 | 30 |
| Drop the log | 1 | 30 | 2 |
| Return two grants | 2 | 2 | 0 |

Steps: 2 + 1 + 5 + 3 + 3 + 1 + 78 + 1 + 2 + 10 + 1 + 2 = **109**.

The refusal arms are also priced, but they are cheaper. The inner one has
only a merge and the outer one is empty. The maximum at each branch
therefore comes from the session arm. Matching a tag is free.

### Where the peak occurs

Each resume may need 10 extra cells while it runs. The storage rule limits
what it can leave behind. A `Recorder` has three fixed cells before and
after the call, and the growth is two, so the net increase is at most
3 × 2 = 6. The three calls start at 8, 14 and 20 and peak at 18, 24 and
**30**.

The third resume is the first point to reach 30. The final push reaches the
same number: 24 after the merges, then 27, then 30. As a check, the two
grants and the array header are three fixed cells, and nine words of growth
charge 27 more. The peak is a tie at **30**, not a sum of the two places.

`connect`, the resumes and `cancel` each need one frame and return it before
the next call. The client makes these calls in sequence, so the depth is
**1**.

### Word arguments and the unsuccessful call

Every resume evaluates two literals at one step each, on top of the public
24. That adds six steps across the session and no cells.

The third call is charged like the others: 26 steps, up to 10 temporary
cells, and growth of two. Its refusal saves nothing in the portable estimate
because the public ceiling covers both exits. The estimate therefore allows
for nine words, although the final array has seven. A particular provider
may do less work on refusal.

## Outcomes

Both splits succeed because 5 >= 3 and 9 >= 5. `connect` fixes the job at
three ticks, five energy units and the data `[97]`.

| Request | Ticks, energy before | Clause that decides | Exit | Ticks, energy after | Data after |
| --- | --- | --- | --- | --- | --- |
| (11,29) | 3, 5 | ticks >= 1 and energy >= 2 | left | 2, 3 | 97,11,29 |
| (31,13) | 2, 3 | ticks >= 1 and energy >= 2 | left | 1, 1 | 97,11,29,31,13 |
| (41,43) | 1, 1 | energy <= 1 | right | 1, 1 | unchanged |

The paired bounds on the left exit make the debits exactly one tick and two
energy units. The append clause fixes both words and their order. On the
third call a tick remains, but one energy unit is too few, so the energy
guard alone forces the right exit. The right clauses preserve both balances
and the data, so 41 and 43 never appear.

## Conservation of the grants

| Resource | Grant | Kept by client | Delegated | Spent | Residue | Final balance |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Ticks | 5 | 2 | 3 | 2 | 1 | 2 + 1 = 3 |
| Energy | 9 | 4 | 5 | 4 | 1 | 4 + 1 = 5 |

`finish` promises to return exactly the balances held by the job. Quota
units cannot be created or silently lost, so the units missing from the
returned shares were spent: 3 − 1 = 2 ticks and 5 − 1 = 4 energy. The totals
agree: 5 = 3 + 2 and 9 = 5 + 4. The client itself spends nothing, and the
provider never holds the two ticks and four energy units kept back.

## Releases

`finish` promises that the returned array has exactly the job's data. The
client then pushes the merged balances, 3 and 5, and drops the log. No
provider call follows that drop, so the last released array is
`[97,11,29,31,13,3,5]` for every compatible provider.

The earlier history is not fixed. The contracts constrain the returned
owners but say nothing about private arrays dropped during a call. For
example, a compatible `sample` could create an empty array and drop it
before returning. That takes two extra steps and one temporary cell, which
a provider can fit within the ceiling of 24 steps and 10 extra cells while
meeting every clause. The history would then contain an extra `[]` before
the final log. The public promises prove the final array as a suffix, but
not as the entire release history, so the answer is `no`.
