budget 109 30 1
exits left left right
spent 2 4
returned 3 5
last 97,11,29,31,13,3,5
complete no

This was worked out by hand from the interface and guides. Nothing has been run.

## Budget

The pool starts empty, so the entry terms `s` and `2*s` contribute nothing.
Each call contributes only its additive constants. The table follows the
success arms, which cost more than either refusal arm.

| Part | Steps | Peak cells during part | Charged cells after |
| --- | ---: | ---: | ---: |
| Grant Ticks and Energy | 2 | 2 | 2 |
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
| Push the tick balance | 4 + 1 = 5 | 27 | 27 |
| Push the energy balance | 4 + 1 = 5 | 30 | 30 |
| Drop the log | 1 | 30 | 2 |
| Return both grants | 2 | 2 | 0 |
| **Total or maximum** | **109** | **30** | |

**Storage kept after a sample.** `sample` allows 10 extra cells while it runs.
A `Recorder` has three fixed cells before the call and three in either arm
afterwards. The declared growth is two words, so the net increase is at most
`(3 - 3) + 3*2 = 6`. The full peak of 10 still counts, but only 6 cells carry
forward.

**Where the peak occurs.** The count first reaches 30 during the third
`resume`, as 20 + 10. It reaches 30 again when the energy balance is pushed,
as 27 + 3. The prefix rule agrees at that second point: three fixed cells (two
accounts and the array header) plus three times a total growth of nine is 30.

**Frames.** Every method advertises one frame, and the calls are sequential.
They reuse that frame, so the depth is one.

**Word arguments.** Each literal costs one step outside the method's price.
The six arguments add 6 steps to the 72 steps for the three `sample` calls.
They add no separate storage charge.

**The unsuccessful call.** The third call costs the full 26 portable steps,
because its arguments are evaluated and the public ceiling covers either exit.
Its 10-cell peak and declared growth of two are also charged, even though the
refusal appends no words and spends no units. A particular provider may use
less.

## Outcomes and data

Both splits succeed, since 3 <= 5 and 5 <= 9. `connect` preserves both balances
and the log exactly.

| Call | Ticks, energy before | Deciding clause | Exit | Ticks, energy after | Log after |
| --- | --- | --- | --- | --- | --- |
| `(11,29)` | 3, 5 | ticks >= 1 and energy >= 2 | left | 2, 3 | 97,11,29 |
| `(31,13)` | 2, 3 | ticks >= 1 and energy >= 2 | left | 1, 1 | 97,11,29,31,13 |
| `(41,43)` | 1, 1 | energy <= 1 | right | 1, 1 | 97,11,29,31,13 |

The left clauses fix the debit at one tick and two energy units, and the data
clause appends the two arguments in order. The right clauses preserve both
balances and the data. One tick remains at the third call, so the shortage is
in energy alone.

## Conservation

| Grant | Initial | Kept outside | Delegated | Spent in session | Residue | Returned |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Ticks | 5 | 2 | 3 | 2 | 1 | 2 + 1 = 3 |
| Energy | 9 | 4 | 5 | 4 | 1 | 4 + 1 = 5 |

`finish` returns the residues and the log exactly. For each grant, spent plus
returned equals the initial amount: 2 + 3 = 5 and 4 + 5 = 9. The balances are
read after the merges, so the client pushes 3 and then 5. The array it drops is
`[97,11,29,31,13,3,5]`.

## Why the full release history is not forced

The client drops its log after the last provider call, so every compatible
provider gives this same **last** array. The clauses describe returned owners
and exits. They say nothing about private arrays released during a call.

For example, a direct implementation of `sample` can split off one tick and two
energy units, spend both shares and push two words. Its portable cost is
1 dispatch + 3 + 3 for the splits + 2 for the spends + 10 for the pushes, or 19
steps. The two splits and two pushes need at most 8 extra cells. Creating and
dropping an empty private array first adds 2 steps and at most 1 cell. The
result, 21 steps and at most 9 cells, fits the ceiling of 24 steps, 10 cells
and one frame and satisfies the same clauses.

If that provider does this on every call, the history is three empty arrays
followed by the client's log. The direct version releases only the client's
log. Both are compatible, so the promises establish the final array but not the
entire history. This is also why the header omits `delivers`.
