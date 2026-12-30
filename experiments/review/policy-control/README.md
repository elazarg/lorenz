# When can the policy guest run out of work?

This isolates the [batch worker's](../batch/README.md) policy stage. The
[freestanding C guest](policy.c) groups synthetic payments in a mutable
table of up to 256 rows. The four streams use the same client with the
[original](../../../examples/plugins/allowance.lorlib),
[early exit](../../../examples/plugins/allowance-fast.lorlib),
[record](../../../examples/plugins/allowance-rows.lorlib) and
[two-slot](../../../examples/plugins/allowance-slots.lorlib) providers.
All five guests use a single Wasm page. They issue one synchronous lookup per
distinct payee in first-appearance order, then offer the complete report
if allowed. No money moves.

Run from a built checkout with Node.js, clang targeting wasm32, wasm-ld
and WABT (`wasm2wat` and `wat2wasm`). Set `LORENZ` to choose the compiler.

```sh
node experiments/review/policy-control/check.mjs
```

The [driver](check.mjs) builds each guest once. It compares status, ordered
queries and replies, offered words, acceptance and credit balances on 150
requests. These include missing limits, zero and maximum words, a wrapped
total, exhausted credits and host refusal. Every attempted import costs one
credit. A low limit allows later lookups to run. A missing key stops them.

## Three ways to budget the C guest

One visit covers one payment, one row comparison, one lookup gate or
the publication gate. A failed credit test counts as a visit. At payment
`i` starting from zero there are at most `i` earlier groups. With `m`
payments and `c` credits the upfront bound is therefore
`m + m*(m-1)/2 + min(m,c) + 1`. At most `min(m+1,c)` imports can run.
The test reaches the visit bound with distinct keys at every size from
zero to 256 payments, for four credit grants. Each one-visit-short upfront
check stops before the first payment visit. The test host has already
staged the words at this point. It can also compute the upfront bound
from length and credits alone.

The [sample](../../../docs/PluginLookup.md) pays 501 twice and 733 once.
It uses five visits to group and three to query and publish. All three
modes deliver the same report at their sufficient grant.

| C rule | Sufficient visits | One visit short | Effects already observed |
| --- | ---: | --- | --- |
| Stop at the next unpaid visit | 8 | Work stop after 7 visits | Both queries |
| Reserve from length and credits | 10 | Denied after 0 visits | None |
| Reserve after grouping | 8 | Denied after 5 visits | None |

The last rule replaces `m` by the actual group count in the remaining
`min(m,c)+1` visits. It can save a large reservation for repeated keys.
It still has to read and group the batch. The Lorenz guests admit the
sample at 1,101 source steps for the original, 813 for early exit,
577 for records and 616 for two slots. All four deny one step short
without imports. C visits and Lorenz steps have different units.

The record and two-slot producers reserve three words per complete pair.
Earlier providers reserve two words per input word. This cuts the six-word
sample's intermediate width from 12 to 9, its total cell grant from
30 to 24 and its call bound from five to four. At 512 words all four
are capped at 257 calls. The following bounds cover every batch of
that length.

| Provider | Source steps | Cells | Guest instructions |
| --- | ---: | ---: | ---: |
| Original | 5,530,665 | 2,560 | 8,983,956 |
| Early exit | 3,433,513 | 2,560 | 7,935,380 |
| Records | 2,118,693 | 2,048 | 3,396,780 |
| Two slots | 2,122,021 | 2,048 | 3,400,372 |

## Count the same Wasm instructions

The [test meter](meter.mjs) adds a counter to copies of the five guests
using WABT's flat listing. A tick precedes each executed instruction in
`run` and its helpers, including control entries and calls. Delimiters
`else` and `end`, instrumentation, input staging and host work cost zero.
The table uses upfront C admission. Full batches use amount one. These
are observed counts, independent of the visit budget.

| Batch | Payees | C visits used / bound | C ticks | Original ticks | Early exit ticks | Record ticks | Two-slot ticks |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Sample | 2 | 8 / 10 | 522 | 1,209 | 1,013 | 994 | 655 |
| 256 identical | 1 | 513 / 33,153 | 22,959 | 4,016,941 | 38,427 | 43,018 | 21,027 |
| 256 alternating | 2 | 641 / 33,153 | 26,722 | 3,853,256 | 56,948 | 59,583 | 22,162 |
| 256 grouped | 2 | 641 / 33,153 | 26,722 | 3,853,256 | 831,140 | 753,130 | 22,162 |
| 256 cycling | 16 | 2,433 / 33,153 | 79,404 | 3,712,066 | 311,202 | 286,978 | 266,245 |
| 256 distinct | 256 | 33,153 / 33,153 | 982,524 | 3,730,066 | 3,206,802 | 2,874,538 | 2,856,040 |

The two-payee batches have identical reports and callbacks. Alternating
0 and 1 puts the first 1 at index 1. Grouping all zeros first puts it at
index 128. In the early exit and record loops, each of 127 later
payments to 1 now scans 127 more nonmatches. The 16,129 extra comparisons cost
exactly 48 ticks each for the word loop and 43 for the record loop.

Why do records lose on short scans? In the emitted code an earlier
match costs 22 ticks in the word loop, which exits after loading the ID.
The record loop takes 45 ticks. It bounds-checks and loads both fields
and computes the row index before comparing IDs. On a nonmatch it saves
the separate iteration and field tracking for the amount. This explains
the change in ranking with order alone.

The two-slot provider keeps the first two payee IDs in locals and updates
their totals in place. It used fewer ticks than C on the three full
batches with at most two payees. C used fewer ticks on the sample and on
the batches with 16 or 256 payees. The record provider still has the
lower certified ceiling of the two Lorenz record-based implementations.

A separate sensitivity check changes only the final payee in the
alternating batch from 1 to 2. Its first appearance triggers a full
scan in the two-slot provider. The extra lookup also applies to C.
The two-slot guest goes from 22,162 to **33,315** ticks and C goes from
26,722 to **26,802**. Neither upfront reservation changes.

The C guest was 948 bytes with clang 21 at `-O2`. The original, early
exit, record and two-slot guests were 881, 894, 1,043 and 1,317 bytes
before instrumentation. Compiler versions can change the counts.
The comparison measures neither native time nor the rest of the worker.

At one tick below each observed sample count, **all five copies trapped
after the host had accepted the report**. The counter uses a deliberately
short external limit. It models a runtime cutoff, independent of each
guest's own grant. The Lorenz certificates apply to the unmodified guests.

The C bound depends on reviewing every loop, table index and import,
and keeping visit charges current after edits. The one-page memory limit
does not check individual array bounds. All guests assume a stable
snapshot and bounded synchronous callbacks that leave guest memory alone.
An application needing reversible publication must provide that protocol
at the host boundary.
