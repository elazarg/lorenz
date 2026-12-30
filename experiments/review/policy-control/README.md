# When can the policy guest run out of work?

This isolates the [batch worker's](../batch/README.md) policy stage. The
[freestanding C guest](policy.c) groups synthetic payments in a mutable
table of up to 256 rows. The [original](../../../examples/plugins/allowance.lorlib)
and [replacement](../../../examples/plugins/allowance-fast.lorlib) use streams.
All three use a single Wasm page. They issue one synchronous lookup per
distinct payee in first-appearance order, then offer the complete report
if allowed. No money moves.

Run from a built checkout with Node.js, clang targeting wasm32, wasm-ld
and WABT (`wasm2wat` and `wat2wasm`). Set `LORENZ` to choose the compiler.

```sh
node experiments/review/policy-control/check.mjs
```

The [driver](check.mjs) builds each guest once. It compares status, ordered
queries and replies, offered words, acceptance and credit balances on 148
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
It still has to read and group the batch. The original Lorenz guest admits
the sample at 1,101 source steps and the replacement at 813. Both deny
one step short without imports. C visits and Lorenz steps have different
units.

## Count the same Wasm instructions

The [test meter](meter.mjs) adds a counter to copies of the three guests
using WABT's flat listing. A tick precedes each executed instruction in
`run` and its helpers, including control entries and calls. Delimiters
`else` and `end`, instrumentation, input staging and host work cost zero.
The table uses upfront C admission. Full batches cycle through the indicated
number of IDs with amount one. These are observed counts, independent of
the visit budget.

| Payments | Payees | C visits used / bound | C ticks | Original ticks | Replacement ticks |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 3 | 2 | 8 / 10 | 522 | 1,209 | 1,013 |
| 256 | 1 | 513 / 33,153 | 22,959 | 4,016,941 | 38,427 |
| 256 | 16 | 2,433 / 33,153 | 79,404 | 3,712,066 | 311,202 |
| 256 | 256 | 33,153 / 33,153 | 982,524 | 3,730,066 | 3,206,802 |

C used fewer ticks on all four batches. Its guest was 948 bytes with
clang 21 at `-O2`, compared with 881 and 894 bytes before instrumentation.
The direct table avoids repeated scans of the full batch. Compiler versions
can change the counts. The comparison measures neither native time nor
the rest of the worker.

At one tick below each observed sample count, **all three copies trapped
after the host had accepted the report**. The counter uses a deliberately
short external limit. It models a runtime cutoff, independent of each
guest's own grant. The original Lorenz certificates apply to the unmodified
guests.

The C bound depends on reviewing every loop, table index and import,
and keeping visit charges current after edits. The one-page memory limit
does not check individual array bounds. Both controls assume a stable
snapshot and bounded synchronous callbacks that leave guest memory alone.
An application needing reversible publication must provide that protocol
at the host boundary.
