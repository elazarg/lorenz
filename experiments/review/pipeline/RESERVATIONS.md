# What is a smaller reservation worth?

**Keep the upfront gate.** The strongest case for a checked length claim
was a step-limited payout. When both steps and cells were tight, even a
perfect count recovered only 5 of 96 valid payouts and 16 of 96 manifests.
Neither reached the threshold set below. All gains under joint limits came
at 90% of the current quote.

Run `python3 -B experiments/review/pipeline/reservations.py` from the
repository root. It checks current prices and source work with `price` and
`trace`, including each full-grant payload and call debit. The manifest
client temporarily joins the unchanged [CSV](../../../examples/plugins/csv-column.lor)
and [path](../../../examples/plugins/paths.lor) streams. Alternative gates
exist only in this simulation. It measures no target savings and makes no
file writes on behalf of simulated requests. The [existing comparison](README.md)
checks the file effect for framed payouts.

## Results

Each column counts correct reports out of 96 valid partial grants.
Current prices deny all of them by construction.

| Rule | Payout steps | Cells | Both | Manifest steps | Cells | Both |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Static success bound | 16 | 0 | 0 | 0 | 0 | 0 |
| Exact claim | 44 | 5 | 5 | 16 | 24 | 16 |
| Stale on six valid requests | 32 | 4 | 4 | 12 | 18 | 12 |
| Late check | 44 | 5 | 5 | 16 | 24 | 16 |

The following figures sum reservations over the 24 valid inputs before
comparison charges. The cell totals add independent reservations across requests.

| Application | Current steps / cells | Static steps / cells | Exact steps / cells |
| --- | ---: | ---: | ---: |
| Payout | 14,722,064 / 12,928 | 14,412,912 / 12,880 | 10,143,288 / 12,466 |
| Manifest | 1,862,544 / 54,756 | 1,860,744 / 54,684 | 1,557,744 / 42,564 |

The exact count cuts payout steps by 31% overall and 49% for all-zero IDs,
but cells by just 3.6% overall. The policy reader and producer scratch
stay live. In manifests with long unrelated notes it cuts cells by 32%.
For long selected paths the saving falls to 2%.

## Costs when nothing is published

These counts include all 160 joint partial grants per application.
A paid shortfall or mismatch stops before the consumer, sends nothing
and keeps the credit. Paid invalidity means one of the passes rejected
its input. The last two columns sum measured source work plus the assumed
comparison costs for each failure group.

| Client and rule | Free denials | Paid invalid | Paid short or mismatch | Invalid steps | Short or mismatch steps |
| --- | ---: | ---: | ---: | ---: | ---: |
| Payout, exact | 131 | 24 | 0 | 755,738 | 0 |
| Payout, late | 99 | 24 | 32 | 755,770 | 20,032 |
| Manifest, exact | 128 | 16 | 0 | 1,062,706 | 0 |
| Manifest, late | 120 | 16 | 8 | 1,062,738 | 262,320 |

The late gate costs 6.4 paid shortfalls per extra payout and 0.5 per
extra manifest. Setting the comparison charges to zero leaves the joint
counts unchanged. Neither input format supplies a decoded count. Even
with a full current grant, each of the six stale claims fails after the
first pass. Claiming zero on every request produces 45 paid mismatches
for payout and 32 for manifests under joint limits, with no reports.

Two counterexamples matter for replacement.

* An echo decoder passes `relink` at identical prices. On wire and policy
  `[1,2,0,1]` with total three it publishes all four words. Assuming a
  two-word discount from the old implementation would underfund payout.
  CSV column one without a skipped header can likewise turn five bytes
  into six. A successful-length guarantee would need its own justification.
* **Exploratory follow-up.** Refund unused first-pass steps before the
  late gate, assuming a free meter. This raises step-only manifest wins
  from 16 to 24 and leaves joint wins unchanged. On wire `[2,4,2,2,0,1]`,
  policy `[2,6]` and total six, the two decoders use 41 and 45 source
  steps including dispatch and validation. At 644 steps and 18 cells the
  first can reserve 595 steps for payout after the eight-step comparison.
  The replacement falls four steps short despite unchanged public prices.

## Protocol fixed before measuring

Compare today's upfront rule with three hypothetical source prices. The
question is whether more valid requests can publish under a partial grant
without making ordinary shortfalls costly. Keep the two existing passes,
one frame, one final credit and the same file effect contract. Use the
existing independent frame, payout, CSV and path oracles. Check the current
quotes, payloads and source charges with the CLI. Simulate alternatives
only. Record paid work even when a request sends nothing.

Use 40 inputs per application. These evenly weighted stress cases do not
estimate traffic or the prevalence of trustworthy length metadata.

* **Payout.** Use 2, 8, 32 and 96 payments of one unit. Cross distinct
  positive IDs, alternating zero and distinct IDs, and all zeros with
  either a compact cap table or a table padded to 256 pairs before the
  real entries. This varies escaping and policy cost independently.
* **Manifest.** Extract CSV column two, skip the header, then retain
  NUL-terminated paths ending in `.csv`. Use 1, 4, 8 and 16 rows.
  Cross path-heavy rows, quoted paths with commas and newlines, and short
  paths with 180 bytes of unrelated data with or without a final newline.
* Each application has 24 valid requests. For each size also include two
  malformed inputs and two rejected by the consumer. Use trailing data,
  bad escapes, a wrong total and a missing cap for payout. Use an open
  quote, a ragged row and an empty path at either end for manifests.

For each of 80 inputs, grant the full current price once. Then grant
25%, 50%, 75% or 90% of steps only, cells only, or both, rounding down.
Keep the other resource and frame fully funded. This gives 96 valid
opportunities and 64 invalid ones per application per constrained resource
group. Count correct reports, free denials, paid invalidity, paid claim
mismatches and paid shortfalls separately. Check missing credit, refusal
and overlarge claims outside the mix.

Three alternatives use the full producer scratch even when the retained
output is shorter. None can send an intermediate payload. Let `n` be
raw length, `w` promised scratch width and `m` retained length.

* **Static.** Price the consumer at `max(n−2,0)`, conditional on a stronger
  guarantee for successful calls. A frame needs a two-word terminator.
  For this CSV mode, a skipped header followed by data consumes at least
  a comma and a newline. Each selected row has another separator available
  to pay for its NUL. Test why neither assumption follows from width alone.
* **Claim.** An optimistic caller knows `m` before the first load.
  Price the consumer at the claimed length, reject claims above `w`
  before reading and compare for equality after producer success. Malformed
  inputs claim zero. Try a stale count one word low on six of the 24 valid
  cases, one size per shape and option. Also stress claims of zero.
* **Late.** Reserve only the first stage initially. On success, test
  affordability at actual `m`, still allowing for the full producer price.
  A failed test has already consumed the first pass. It cannot trigger
  a free retry with the original grant.

For policy length `p`, the first payout stage costs at most `8n+9` steps
and holds `n+p+w` cells with `w=n`. For manifests the first stage costs
`77n+61` steps and holds `n+w` cells with `w=n+1`. The consumer adds
`b` cells and either `21b²+10bp+37b+31` or `25b+17` steps for its
chosen input bound `b`. To measure the first stage in isolation, subtract
the two standalone publication steps on success.

Model four extra steps per word comparison and branch. Charge one comparison
for a claim check and two for the late gate. Ignore price arithmetic and any
cost of obtaining a claim. Repeat with zero surcharge as a sensitivity
check. Count the smaller price as a practical win only if it preserves
full-grant delivery with correct metadata, recovers at least 20 of 96
valid joint shortfalls **in each application**, and costs at most one
paid affordability failure per extra joint publication. Report costs of
validation failures separately.
