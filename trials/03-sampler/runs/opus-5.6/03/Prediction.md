budget 109 30 1
exits left left right
spent 2 4
returned 3 5
last 97,11,29,31,13,3,5
complete no

## Budget calculation

This was worked out by hand from the published interface and the portable
rules. No tool was run. All the step polynomials are constants, so the
whole-pool size `n` does not change the step bound. Growth is 1 for the
first push, 2 for each of three `sample` calls and 1 for each of the last
two pushes, 9 in total.

The table follows the path where both splits succeed. It is the most
expensive path in steps, peak and final charge.

| Part | Steps | Peak cells | Charged cells after |
| --- | ---: | ---: | ---: |
| Two grants | 2 | 2 | 2 |
| Create the array | 1 | 3 | 3 |
| Push 97 | 4 + 1 = 5 | 6 | 6 |
| Split off three ticks | 2 + 1 = 3 | 7 | 7 |
| Split off five energy | 2 + 1 = 3 | 8 | 8 |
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
| **Total** | **109** | **30** | **0** |

**Net storage.** `sample` may need 10 extra cells while it runs. The
recorder occupies three fixed cells before and after, and the call grows
the log by at most two words. Its net charge is therefore at most
0 + 3 × 2 = 6 cells, not 10. After the last array is dropped, only the two
grants remain charged.

**Peak.** The bound reaches 30 twice. The third `resume` starts at 20 and
needs 10 more. The final push starts at 27 and adds 3.

**Frames.** Each method publishes one frame, and the calls run in sequence
and reuse it. The bound is one frame.

**Word arguments.** Each `resume` evaluates two literals at one step each.
This adds 2 steps per call and 6 in total, on top of the published 24. The
quota and array arguments add no expression cost.

**Unsuccessful call.** The estimate charges the third `resume` in full: 26
steps, a 10-cell peak and growth of two words. The public ceiling covers
both exits, so a refusal earns no discount. A linked provider may refuse
more cheaply. The refusal spends no ticks or energy.

## Outcomes

The requests for 3 of 5 ticks and 5 of 9 energy are both within the
balances, so both splits succeed. `connect` fixes the recorder's balances
at exactly (3, 5) and its data at `[97]`.

| Pair | Ticks, energy before | Clause that applies | Exit | Ticks, energy after | Data after |
| --- | --- | --- | --- | --- | --- |
| (11,29) | 3, 5 | ticks >= 1 and energy >= 2 | left | 2, 3 | 97,11,29 |
| (31,13) | 2, 3 | ticks >= 1 and energy >= 2 | left | 1, 1 | 97,11,29,31,13 |
| (41,43) | 1, 1 | energy <= 1 | right | 1, 1 | unchanged |

The left clauses fix the exact debit and append the two words in order. The
right clauses preserve both balances and the data. The third call fails for
lack of energy even though one tick remains.

## Conservation

`finish` returns exactly the recorder's balances and data, so one tick and
one energy unit come back.

| Resource | Granted | Kept by client | Delegated | Residue | Returned | Spent |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Ticks | 5 | 2 | 3 | 1 | 2 + 1 = 3 | 2 |
| Energy | 9 | 4 | 5 | 1 | 4 + 1 = 5 | 4 |

For each resource, the grant equals the amount returned plus the amount
spent. The client contains no `spend`, so all spending happens within the
delegated shares. The client then appends the merged balances 3 and 5, and
the log becomes `[97,11,29,31,13,3,5]`.

## Release history

The client drops the log after its last procedure call. Only quota returns
follow, so this array is the last release for every compatible provider.

The promises do not make it the only release. They constrain exits,
balances, counts, returned data and prices. No clause forbids a method from
dropping a private array. For example, `sample` could create and drop an
empty array before doing its normal work. That costs two steps and one
temporary cell. A direct implementation with two splits, two spends and two
pushes needs about 19 steps including dispatch, so the addition fits under
the ceiling of 24 steps and 10 cells. The release history would then
contain empty arrays before the final log, while every published clause
still held. The answer to `complete` is therefore `no`.
