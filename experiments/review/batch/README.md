# A payment batch with a limited audit buffer

Can another implementation predict which report will be published,
how many callbacks will run and what the caller keeps? This is the
[roadmap](../../../docs/Roadmap.md) reference experiment. All records
are synthetic. No money moves.

From the repository root with Node.js installed, run

```sh
lake build lorenz
export LORENZ=.lake/build/bin/lorenz
node experiments/review/batch/driver.mjs
node experiments/review/batch/check.mjs
```

The [driver](driver.mjs) compiles three modules once and checks each
one at the input lengths it actually sees. The first command using Node
shows two requests sharing an audit. [The comparison](check.mjs) predicts
the outcomes in plain JavaScript using a map of totals, ordinary integer
arithmetic, length formulas and a separate decoder.

## Predict the next call

Start with the audit `[777,1,0]`. Decode the bytes
`f5 03 c4 13 dd 05 b0 09 f5 03 bc 05` as canonical unsigned LEB128.
The pairs pay 501 twice and 733 once. The control total is 4,400.
The policy snapshot allows 3,500 for 501 and 1,200 for 733.
Expect `[501,3200,300,733,1200,0]` in order of first occurrence.
Each triple gives the payee, subtotal and unused allowance.

Give each transport its quoted source grant. Give the owning procedure
two frames and vary its steps and cells. Supply five shared call credits
and a sink that always accepts complete reports.

| Steps | Cells | Decision | Credits spent | Step refund on the offer | Retained words |
| ---: | ---: | --- | ---: | ---: | ---: |
| 47 | 19 | Space refusal | 5 | 9 | 3 |
| 47 | 20 | Owner denied | 4 | No offer | 3 |
| 65 | 20 | Owner denied | 4 | No offer | 3 |
| 66 | 20 | Published | 5 | 0 | 9 |

The first four credits pay for the decoded batch, two policy queries and
the private transfer of the report. The fifth buys the owner's offer,
including a report that space ran out. The driver declines a space
refusal locally. Only a successful append can reach the external sink.

The inputs occupy 11 cells including two headers. At 19 cells a
nine-cell replacement cannot fit. The procedure can afford to return a
refusal and does no second pass. At 20 cells the allocation fits, so the
procedure must also pay 19 steps to replay the six-word copy. A denial
leaves the audit alone and makes no offer. On publication the old
three-cell payload is released.

## What the check covers

The 45 fixed requests and 128 generated requests (seed `0x2b1d703a`)
compare audit contents, offers, policy reads, credits, stage grants,
outcomes and owner receipts. Cases include malformed tails, a wrapped
control sum, a missing limit, cancellation, one unit short on each
source axis, all 256 keys, and an exact fill of the 4,096-word audit.
The run produced 41 accepted requests. The other 132 left the audit
unchanged. The model checks the guest ceiling selected for each stage
against its certificate. It does not predict instruction counts.

The [decoder](../../../Proofs/VarintRoundTrip.lean),
[lookup](../../../Proofs/AllowanceBytes.lean) and
[owner](../../../docs/OwnerAppend.md) have separate checked boundaries.
This experiment tests their JavaScript orchestration. Each module has
its own one-page memory. A stage gets a fresh source grant and the
remaining credits. Earlier callbacks stay charged on later failure.
The owner grant separately pays for staging both dense arrays, planning
and appending. The reported staging steps are included in that grant.

The reference driver compacts each accepted audit, reports the number
of words copied and stages it afresh next time. The host supplies input
bytes, takes a snapshot of the whole policy map, caches instances and
copies payloads. The grants do not bound this host work, the sink's
runtime, or any external effects before a sink throws. A single
verified budget for the whole request remains an open goal.

## Keep spare capacity for the next report

With the same build and environment, run
`node experiments/review/batch/retained.mjs`. This compares two ways
of appending the same eight reports to an initially empty buffer. Both
finish with the same 39 words.

| Owner path | Logical steps | Peak cells | Sum of transport step quotes | Sum of guest operation ceilings |
| --- | ---: | ---: | ---: | ---: |
| Compact and start fresh | 690 | 113 | 1,477 | 3,793 |
| Keep spare capacity | 434 | 80 | 1,685 | 4,457 |

The [second path](retained.mjs) uses a single owner grant of
`[434,80,2]`. It includes staging and all eight source releases. The
destination capacities are 6, 12, 12, 24, 48, 48, 48, 48. Nine spare
slots remain. Resuming avoids repeated allocation in the source model
but adds work to check the extra input metadata in the guest.

The two columns on the right cover the append transports only. The
reference path leaves compaction and disposal to JavaScript. The
resumed path takes the reports from that run and replays their appends
with [explicit handoffs](../../../docs/OwnerAppend.md#keep-the-destination-and-change-the-source).
The script also accepts a space refusal at 19 cells, keeps both owners
and retries at 20. This differs from the reference driver's choice to
decline the refusal and leave the original audit in place.
