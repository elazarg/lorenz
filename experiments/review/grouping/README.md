# Grouping without a new primitive

From a built checkout with Node and WABT, run the experiment or inspect
one generated provider. Set `LORENZ` to choose the compiler.

```sh
node experiments/review/grouping/check.mjs
node experiments/review/grouping/check.mjs payments hybrid
node experiments/review/grouping/check.mjs devices slots
```

The [controls](programs.mjs) preserve first-seen order for payment totals
and sparse device ID counts with unsigned maxima. Both accept at most 256
pairs. Payments use the [existing producer and consumer](../../../examples/plugins/allowance-rows.lorlib)
as the baseline. The consumer stays unchanged.

* `last` skips consecutive repeats and `two` remembers the last two misses.
* `marks` sets one of 256 **position** bits for every matching row during
  a full scan. Key collisions cannot suppress a different ID.
* `slots` updates pending totals for the first two distinct IDs in place,
  falling back to the baseline scan for all others.
* `suffix` probes just the later IDs, reading values and marking positions
  only on a match. `hybrid` handles the first two IDs with slots and all
  other IDs with suffix scans. Each scans at most one suffix per group.
  The 256-row limit determines the mask size and countdown cap.

The [driver](check.mjs) checks original and independently [metered](../policy-control/meter.mjs)
one-page guests against a JS Map oracle. It checks status, ordered lookups,
replies and attempted publication, including invalid amounts, incomplete
pairs, control overflow, missing or low limits, quota, refusal and short
grants. It asks `certify --replace` about the same bytes. These checks
sample application behavior. Certification checks each program against
its own source.

## Observed Wasm instructions on 256 pairs

| Workload | Rows | Last | Two | Marks | Slots | Suffix | Hybrid |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Payments alternating | 59,583 | 61,885 | 40,190 | 57,074 | 22,162 | 51,813 | 22,176 |
| Payments grouped | 753,130 | 39,152 | 40,190 | 57,074 | 22,162 | 48,384 | 22,176 |
| Payments late three | 769,662 | 763,328 | 765,128 | 79,406 | 510,699 | 55,411 | 35,323 |
| Payments distinct | 2,874,538 | 2,876,840 | 2,879,402 | 2,893,238 | 2,856,040 | 951,100 | 940,767 |
| Devices grouped | 752,299 | 37,817 | 38,855 | 55,739 | 25,645 | 47,037 | 25,651 |
| Devices late three | 768,609 | 762,025 | 763,825 | 77,853 | 512,515 | 53,832 | 36,951 |
| Devices distinct | 2,845,513 | 2,847,819 | 2,850,381 | 2,864,217 | 2,827,011 | 920,289 | 909,952 |

Late three starts with 128 copies of one ID, then cycles through three
others. At 16 cycling payees hybrid uses 134,127 ticks versus 79,404
in the [C control](../policy-control/README.md).

## Admission tradeoff

At 512 payment words rows, slots and hybrid respectively certify 3,396,780,
3,400,372 and 4,988,614 guest instructions at 1,043, 1,317 and 1,608 bytes.
All reserve 2,048 source cells. On the six-word sample hybrid charges
83,958 steps and 1,542 cells versus 577 and 24 for rows. The inner
countdown is priced at its full cap and the outer reserves 768 words
even on short batches. Last, two and slots fit the original payment
client. None of the alternatives fit the tighter row providers.
Slots needs unlabeled output for updates. Suffix needs untyped input
for indexed reads. Hybrid needs both.
