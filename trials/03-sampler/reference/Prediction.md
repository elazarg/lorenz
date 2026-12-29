budget 109 42 1
exits left left right
spent 2 4
returned 3 5
last 97,11,29,31,13,3,5
complete no

## Reasoning

The first two payments take the delegated balances from `(3,5)` to
`(2,3)` then `(1,1)`. Both start with enough of each resource, so the
left guard applies. Energy at most one forces the right exit next. It
restores both balances and the contents. Each success appends the two
arguments in order. After cancellation and merging, the balances are
`(5−3+1,9−5+1) = (3,5)`. The program therefore spends two ticks and
four units of energy. It appends those final balances after the samples.
The public guarantees constrain the returned log. A temporary array
could be dropped inside a call, so only the final array is forced.

The pool starts empty. Growth is nine, one for the initial push,
six for the calls and two for the balances. The public prices have
constant additive terms. Dispatch is already included in each.

| Operation | Steps | Cumulative charged cells |
| --- | ---: | ---: |
| Two grants, array and first push | 2 + 1 + 5 | 6 |
| Two literal splits | 3 + 3 | 8 |
| Connect | 1 | 8 |
| Three attempts at the full price, with two word arguments each | 3 × (24 + 2) | 38 |
| Cancel and merge twice | 1 + 2 | 36 |
| Push two balances | 5 + 5 | 42 |
| Drop and return two quotas | 1 + 2 | 39 |

This sums to 109 steps. A split refusal skips the calls. It also
skips any merges of unobtained shares. Even charging one cell for each
split, these arms have at most eight charged cells before the two
balance pushes, so neither dominates the success path. The sample refusal receives the same public
price as success. The peak of 42 occurs on the last push. Sequential
calls reuse one frame. The last entry in the cells column is a bound
carried by the calculation. All live owners are discharged on return.
