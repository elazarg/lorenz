# What does a caller buy?

A payment can change what the next owner can afford, even when two
implementations spend the same amount. A second experiment finds a
scheduling decision that independent unit prices cannot explain.
Both experiments use ordinary [quota owners](../../docs/Quotas.md).

Run from the repository root.

```sh
lake build lorenz
lake env lean experiments/review/economy/Allocation.lean
python3 -B experiments/review/economy.py
```

The [probe](economy.py) accepts `--lorenz PATH`. It generates its
variants in a temporary directory. The archived study at
`pre-greenfield:experimental/economy` simulated a seller balance
outside the language. Here the parties hold separate owners of the
same quota. Calls, steps and storage keep their own meanings.

## Who can spend the proceeds?

The [client](economy/client.lor) divides four credits equally.
The [service](economy/vendor.lorlib) appends 17 for a price of two.
It consumes one credit and transfers the other to the seller. That
owner now holds three credits. The next job needs all three to append
99. The portable header proves publication of `[17,99]` and spending
of four for any conforming provider. Reducing the initial grant to
three leaves the buyer with one. Both jobs refuse, the output is empty
and all three credits come back.

Remove just the balance postconditions. A replacement can now swap
the two owners on success. Close immediately after the first job,
merging the balances. Both implementations publish `[17]` and consume
one credit. Both require 20 steps, five cells and one frame. The quota
peak is four and three credits come back. Nevertheless the seller's
owner holds three in one run and zero in the other. The same follow-up
request succeeds in only one.

Two controls isolate the distinction. Restoring the clauses rejects
the swapped provider. Even on immediate closure, the detailed
audit records different merge amounts. The compiled WebAssembly for
one client fails certification against the other. Public result
comparison and machine certification observe different facts.

## Which requests should run first?

Start with `k` boards, `2k` chips and `k` calls. Offer `k` copies of
each job. Try each once, in order. A failed request spends nothing.
The client counts published records. This is a chosen objective.

| Job | Boards | Chips | Calls | Records |
| --- | ---: | ---: | ---: | ---: |
| A, using [assemble](../../examples/stock/stock.lorlib) | 1 | 2 | 0 | 3 |
| B | 1 | 0 | 1 | 2 |
| C | 0 | 2 | 1 | 2 |

At `k = 1` every pair conflicts. A first gives three records. B or C
first gives two. At `k = 2` repeating the winning choice gives six.
Running one of each gives seven. Across all 90 orders, 12 delivered
four, six delivered six and 72 delivered seven. Each generated header
checks the exact ordered words and spending across provider changes.

The [arithmetic proof](economy/Allocation.lean) treats arbitrary
nonnegative integer job counts `a,b,c`. Capacity gives
`a+b ≤ k`, `a+c ≤ k` and `b+c ≤ k`. Adding three copies of each of the
first two inequalities and one of the last gives
`2(3a+2b+2c) ≤ 7k`. The unique optimum is `floor(7k/2)` records, with
`a = ceil(k/2)` and `b = c = floor(k/2)`. The proof concerns the
bundle model. The program checks cover the stated small stocks.

**Can one nonnegative price per resource support that optimum?**
Require each accepted job to be worth at least its cost, each rejected
job to be worth at most its cost, and unused resources to be free.
Allow ties. With odd `k` one call is unused. The rejected B and C
copies therefore require a board to cost at least two and two chips
to cost at least two. Together they cost at least four, too much for
the accepted A. With even `k`, prices `(1.5, 0.75, 0.5)` support the
optimum. As a control, increase A to four records. Prices `(2,1,0)`
then support running all copies of A at any stock. Lean checks these
claims for rational prices represented by a common positive scale.
Prices here express tradeoffs in records and grant no spending rights.

## Does it matter when the provider is chosen?

All 90 two-copy orders quote 132 steps, 46 cells and one frame.
At 128 cells and one frame the probe checks each linked step threshold
and a denial one step below, for both the board-first and
[chip-first](../../examples/stock/chips-first.lorlib) providers.

| First step budget reaching this result | Best records | Optimal orders for each provider | Optimal with either |
| ---: | ---: | ---: | ---: |
| 60 | 4 | 6 | 0 |
| 61 | 6 | 6 | 6 |
| 69 | 7 | 52 | 44 |

At 60 steps the caller must know which provider was selected to pick
an admissible order. At 61 steps `AABBCC` works for both. The last
column covers these two implementations only. The portable quote
covers every legal replacement.

## What belongs in Lorenz?

Keep per-owner settlement in contracts. Give a
planner the acceptable outputs, budgets, candidate providers and the
client's objective. Compare feasible plans directly when requests are
indivisible. These experiments supply no universal exchange rate,
independent account authentication, clock or source of credit for
unfunded obligations.
