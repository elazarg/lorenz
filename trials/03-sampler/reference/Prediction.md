budget 109 30 1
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

| Operation | Steps | Peak | Charged cells after |
| --- | ---: | ---: | ---: |
| Two grants, array and first push | 2 + 1 + 5 | 6 | 6 |
| Two literal splits | 3 + 3 | 8 | 8 |
| Connect | 1 | 8 | 8 |
| First attempt, with two word arguments | 24 + 2 | 18 | 14 |
| Second attempt | 24 + 2 | 24 | 20 |
| Third attempt | 24 + 2 | 30 | 26 |
| Cancel and merge twice | 1 + 2 | 26 | 24 |
| Push two balances | 5 + 5 | 30 | 30 |
| Drop and return two quotas | 1 + 2 | 30 | 0 |

This sums to 109 steps. An attempt may use ten extra cells while it
runs. The recorder has three fixed cells before and after, and each
attempt grows the log by two. The storage rule therefore leaves at most
3 − 3 + 3 × 2 = 6 cells charged afterwards. The other four are available
to the next attempt. The calculation uses the public growth on both
exits, so the refused third attempt is charged like a success.

The peak of 30 occurs twice, during the third attempt and on the last
push. A split refusal skips the calls. It also skips any merges of
unobtained shares. Those arms have at most eight charged cells before
the two balance pushes, so neither dominates the success path.
Sequential calls reuse one frame. The last column is a bound carried by
the calculation. All live owners are discharged on return.
