# Predict a portable pool budget by hand

Use `lorenz interface LIBRARY --resources` for prices and storage ranges.
This worksheet covers a pool built from named procedure calls and basic
owner operations. It gives a sufficient budget. The checker can tighten
it using the sizes proved at individual calls. For a particular execution
use the [gate prices](Prices.md) and the chosen provider's behavior.

## Read one procedure price

Suppose a procedure advertises the following price.

```text
steps<=s+(2*n + 7) cells<=2*s+3 frames<=2 n=s+1
```

A caller pricing that procedure **in isolation** at logical input size
`s` uses the whole line, with `n = s+1`. Its dispatch and nested frames
are already included. Add the cost of expressions passed as word arguments.

When composing the **whole pool**, use the four contributions below.
The checker pays the entry terms `s` and `2*s` once for the enclosing
program, which starts empty. Array potential and released capacity are
accounted for in that rule. There is no separate charge of those two
terms at each call.

| Contribution | Read from the example |
| --- | --- |
| Growth | 1, the additive term in `n=s+1` |
| Steps | `2*n + 7`, using an upper bound on input size plus growth |
| Cells | 3 extra cells, conservatively kept by the caller |
| Frames | 2 during the call, returned on exit |

The same calculation applies to `resume` and `cancel` via the methods
declared on the handle. `if fits` uses the isolated price at the current
handle size. It charges four steps for the test itself.

## Growth from input size

The [append procedure](../lib/append.lorlib) accepts a destination and
a source. It can append every source word. Its inferred bill is

```text
steps<=s+(6*n + 6)+3*w cells<=2*s+0+3*w frames<=2 n=s+0+w w=min(4294967295,1*s+0)
```

`s` counts the words in **both** arrays on entry. The source has at
most `s` words, and the allocator takes a 32-bit width. So `w` bounds
the additional slots. Each contributes three steps and three cells to
the allowance. On three input words, use `w = 3` and `n = 6`. The
standalone price is 54 steps, 15 cells and two frames. This includes
both passes even if the actual request fails after the first.

For a sequence, update the size before pricing the next call. Two
successive uses at size `s` can add at most `s` and then `2*s` words,
for a total of `3*s`. The checker [composes these bounds](../Lorenz/Width.lean),
limits the total by the sum of the caps and takes separate maxima of
the coefficients at a branch. The same rule applies to each loop visit.
A replacement must fit the original fixed growth, cap, slope and constant
term. This test can decline some valid pointwise comparisons.

When a stream declines, its input returns intact. The first gate still
counts toward peak demand. The [refund rule](../Lorenz/Refund.lean)
lets the refusal branch start with the original size, after paying
for one planning pass, dispatch and at most two reservation steps.
For the [frame retry](Owners.md#retry-a-frame-reservation), three passes
can run across two attempts. Only one output can be retained. The
[explicit budget syntax](Pool.md#procedure-ceilings) can publish the
same bound as inference or a looser one.

## Compose the whole pool

For fixed growth, add it along each sequence, take the larger growth across a
branch and multiply by the visit count for a loop. This gives the
whole-pool `n`. Using that value for every call is safe. The checker
also tries [local sizes](Prices.md#sizes-at-a-call) using each procedure's
declared growth and postconditions. For example, a call with a two-word
input and growth one can use `n = 3` even if the pool allocates a larger
array afterward. An expression costs one step per literal, read or ordinary
operator.

| Operation | Growth | Steps | Change in charged cells |
| --- | ---: | ---: | ---: |
| Create array | 0 | 1 | +1 |
| Initial quota grant | 0 | 1 | +1 |
| Split a quota, including `if split` | 0 | 2 plus amount expression | +1 |
| Merge, spend or final return | 0 | 1 | −1 |
| Create saved word | 0 | 1 plus initializer | +1 |
| Set saved word | 0 | 1 plus expression | 0 |
| Push | 1 | 4 plus value expression | +3 |
| Trim, even when empty | 0 | 3 | 0 |
| Drop array or saved word, publish array | 0 | 1 | −1 |
| Pack, unpack, inject, match a tag | 0 | 0 | 0 |
| Issue a literal width w, on both arms of its `match` | w | 2 + 3w | +3w |
| Fill a ticket | 0 | value expression | 0 |
| Cancel a ticket directly | 0 | 0 | 0 |
| Plain `if` test | 0 | 1 plus expression | 0 |
| `for x in a upto N` | N times the body | N times (1 plus the body) | See loops below. The hidden counter takes no cell. |
| Procedure or method | public growth | public step polynomial plus word arguments | public cell constant |

Add steps along a sequence. Track a running cell count starting at zero
and remember its highest value. At a branch, compute the peak and final
count for each arm. Keep the larger peak and continue with the larger
final count, even if they come from different arms. Take the
larger step cost and frame depth independently. Both arms count even if
one is impossible on the example input. A counted repeat costs one extra
step per scheduled visit. Sequential calls reuse their frames.

Apply the [storage rule](../Lorenz/Reclaim.lean) to each statement
and to the prefix ending there. Suppose the fixed part of the input
occupies at least `a` cells and the output at most `b`. The **net**
increase cannot exceed `b − a` plus three times the growth of that
statement or prefix. Omit the growth term when the result has no
arrays. Keep the smaller net and retain the entire peak. This can return
storage even across a call whose public price allows a large temporary.

For a `repeat` or counted read with `N` positive visits, first apply the usual rule for
`N` copies of the body. Then calculate a second price using the
[fixed storage range](Prices.md#storage-across-visits) at the loop
boundary. Add the widths of the owners' ranges once. Call this sum `r`.
Set `d` to three times the body's growth if any owner can hold an array,
or zero otherwise. For a single visit with peak `p` above its starting
count, the second bill adds

* `r + (N − 1) × d + max(p, d)` to the starting count for the peak,
* `r + N × d` to the starting count for the final charge.

Keep the lower peak and the lower final charge independently. Zero
visits need no cells. For instance, a sealed choice between one and two
saved words gives `r = 1` and `d = 0`. A visit needing one temporary cell
can run a thousand times with two cells above the starting count.

## Check a calculation

In [the stack example](../examples/stack.lor), three pushes and one unit
of procedure growth give `n = 4`. The three procedures in
`lorenz interface examples/lib/stack-replace.lorlib` contribute 1, 17 and 1
steps, plus one step for the argument 31. They add three cells in total.
The two array creations cost two steps. The initialized saved word costs
two. Pushes cost fifteen and drops cost three. Thus the step bound is
42. The charged cell count reaches 11 at the exchange. Dropping
`slots` leaves just the saved word. Creating the result array and
pushing the word bring the count to five. The deepest call needs two frames.

```sh
.lake/build/bin/lorenz portable examples/stack.lor 42 11 2
```

The linked implementation also verifies the pool's delivery promise at
35 steps, 4 cells and 2 frames. That smaller allowance relies on the
actual selected code and execution paths. The portable result permits
any conforming procedure implementations and guarantees admission.

## Price a batch

The [batch](../examples/quotas/lease.lor) holds one slot across 4,096
calls. The [provider](../examples/quotas/exact.lorlib) promises at most
five steps, one cell and one frame at size zero. The two quota grants
and their returns cost four steps together. Splitting a slot and
merging it back cost four more. Each visit needs a step for the loop
and five for the call. This gives `8 + 4096 × 6 = 24584`.

At the loop boundary the two grants and the share occupy three cells.
Only the call needs another. It returns the same types to the loop, so
all visits share one temporary cell and the single frame. None of the
4,096 calls can use the slot, which stays with the caller. Each takes
one unit of `Calls` until the ninth call consumes the last unit.

```sh
.lake/build/bin/lorenz portable examples/quotas/lease.lor 24584 4 1 --spends Calls=9,Slots=0
```

## Price a production line

The [pool](../examples/stock/line.lor) starts with three boards and five
chips. Each kit needs one board and two chips. It attempts four kits
and records a one for each success and a zero for each refusal, followed
by the returned stock. Read the interface before choosing an implementation.

```sh
lorenz=.lake/build/bin/lorenz
p=examples/stock
"$lorenz" interface "$p/stock.lorlib" --resources
"$lorenz" portable "$p/line.lor" --spends Boards=2,Chips=4
"$lorenz" require "$p/line.lor" 67 1 --drops 1,1,0,0,1,1 --spends Boards=2,Chips=4
"$lorenz" relink "$p/line.lor" "$p/stock.lorlib" "$p/chips-first.lorlib"
```

The line `resources fixed=2 arrays=no quotas=[Boards,Chips]` tells us
that the two owners in `Stock` need two fixed cells in every state.
The public price of `assemble` contributes nine steps and two cells.
A quota's amount contributes zero growth. Creating the sealed stock
and unpacking it each take one dispatch step. Each push costs five
portable steps including the expression, and adds three charged cells.

Assembly returns the same fixed owners and has zero growth, so its
two temporary cells are available again for the push. Each visit adds
three cells for the record. The fourth visit starts at 12 and reaches 15.

| Part | Steps | Peak during part | Charged cells after part |
| --- | ---: | ---: | ---: |
| Grant two owners, create the record array | 3 | 3 | 3 |
| Call `inventory` | 1 | 3 | 3 |
| Four loop ticks, assemblies and pushes | 4 × (1 + 9 + 5) = 60 | 15 | 3 + 4 × 3 = 15 |
| Call `count` and push both balances | 1 + 2 × 5 = 11 | 21 | 21 |
| Drop the array, return the grants | 3 | 21 | 0 |

The portable estimate is **78 steps, 21 cells and one frame**. Releasing
the last array leaves just the two grants, which the pool returns.

The [exit clauses](Postconditions.md) require both components for
success. The first two calls leave balances of (2, 3) and (1, 1).
The other two attempts must refuse and retain (1, 1). The payment
is therefore two boards and four chips under **every conforming
procedure replacement**. The concrete check additionally verifies
the record `[1,1,0,0,1,1]`.

At 15 cells the [boards-first provider](../examples/stock/stock.lorlib)
takes 67 steps. The [chips-first provider](../examples/stock/chips-first.lorlib)
takes 59. A refusal after setting aside a board costs seven steps
including dispatch, compared with three for an immediate shortage.
The two refusals save eight steps together. Both versions need the same
peak while the array grows from four to eight words.

## Send one receipt per kit

The [second client](../examples/stock/receipts.lor) uses the same stock
and a [resumable worker](../examples/quotas/worker.lorlib). On each
successful assembly it asks the worker to append 17 to the receipt log.
A refusal keeps the kit. With four credits the only obstacle to a send
is space. How much space should we prepare?

A successful call needs credit and at least one spare position to
**guarantee** progress. The worker may also grow the log if space is
available. The stock contract guarantees exactly two kits. Pushing and
trimming two placeholders leaves an empty log with at least two spare
positions. `start` transfers this lower bound to `job.room`. On each
success `send` reduces the guarantee by at most one. Both receipts must
therefore be paid for, even with a different conforming worker.

| Part | Steps | Peak charged cells |
| --- | ---: | ---: |
| Three grants and an empty array | 4 | 4 |
| Two pushes, two trims, four loop ticks | 20 | 10 |
| `inventory` and `start` | 2 | 10 |
| Four attempts with a send on the success arm | 4 × (1 + 9 + 1 + 11) = 88 | 23 |
| `stop` via `cancel`, then `count`, drop and return | 6 | 23 |

Each attempt needs at most four additional cells. The two cells
required during assembly are available again during the send. The two sealed owners have fixed sizes. Only the log can grow,
at one word per attempt, so the fourth attempt starts at most nine
cells above the first. The portable price is **120 steps, 23 cells
and one frame**. With three boards and five chips the actual program
needs 85 steps and eight cells, and returns one of each part and two
unused call credits.

```sh
lorenz=.lake/build/bin/lorenz
"$lorenz" interface examples/quotas/worker.lorlib --resources
"$lorenz" portable examples/stock/receipts.lor --suffix 17,17 --spends Boards=2,Chips=4,Calls=2
"$lorenz" require examples/stock/receipts.lor 85 1 --drops 17,17 --spends Boards=2,Chips=4,Calls=2
"$lorenz" funding examples/stock/receipts.lor 8
```

With no preparation the price drops to 100 steps and 17 cells, but
the portable call interval widens to `0..2`. One prepared position
gives `1..2`. Preparing four positions costs another 20 steps and six
cells beyond two with the same guarantee. The worker's
[append promise](Postconditions.md#appending-words) specifies both 17s
in the returned log. The `--suffix` proof fixes the last array across
replacement. The header's `delivers ([17,17])` also rules out
any extra array drops when linking.
