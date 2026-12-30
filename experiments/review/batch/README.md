# A payment batch with a limited audit buffer

Can another implementation predict which report will be published,
how many callbacks will run and what the caller keeps? This is the
[roadmap](../../../docs/Roadmap.md) reference experiment. All records
are synthetic. No money moves.

With Node.js installed, run from the unpacked download or checkout.

```sh
if [ -x ./lorenz ]; then
  export LORENZ=./lorenz
else
  lake build lorenz
  export LORENZ=.lake/build/bin/lorenz
fi
node experiments/review/batch/driver.mjs
node experiments/review/batch/check.mjs
```

The [driver](driver.mjs) compiles three modules once and checks every
supported length at installation. The first command using Node
shows two requests sharing an audit. [The comparison](check.mjs) predicts
the outcomes in plain JavaScript using a map of totals, ordinary integer
arithmetic, length formulas and a separate decoder.

## Run without the compiler after installation

Run `node experiments/review/batch/installed.mjs` with the same `LORENZ`.
[The example](installed.mjs) calls `installBatch()` before accepting
requests. It installs the decoder, all three policy choices, the owner
and the function that calculates the whole request grant. After that,
plans, fresh workers and changes of policy need no subprocess. The test
makes the checker unavailable, then tries 257 batches. For each it checks
a short grant, a refused offer and a successful append.

Each [one-reader installation](../../../docs/PluginHost.md#install-once-for-a-range-of-lengths)
stores a row of five bounds per input length. There are 13,105 decoder
rows, 513 per policy and 769 for the append. The host shares the checked
code, retains up to eight bound instances per stage per worker and
creates an instance for a new length. Source cells and each guest's page
count exclude these host allocations.

Call `snapshotLimits(entries)` from [driver.mjs](driver.mjs) once per
policy revision. Pass its result as `limits` on any number of requests.
The host copies and checks every key and value at installation. It then
queries this private table only when the guest spends a credit on a
lookup. A normal Map is still supported and is copied on each request
that reaches the policy.

## Reserve before reading any data

Run `node experiments/review/batch/funded.mjs`. The [budgeted driver](budget.mjs)
asks for the current audit size and a byte count before reading any
payload, taking a policy snapshot or contacting a sink. It declines a
short grant without touching those inputs. The lower-level driver also
allows a caller to test smaller grants one stage at a time.

For `b` input bytes put `m = min(b,512)`, `k = floor(m/2)` and `t = 3*k`.
Each decoded word needs at least one byte. Each new payee needs a complete
pair. Its report consumes exactly three words. This gives a bound before
the contents are known, including cases where a stage skips or refuses.

| Resource | Bound from 12 bytes and 3 audit words | After the actual handoffs |
| --- | ---: | ---: |
| Transport step quotes added | 4,414 | 1,806 |
| Peak borrowed cells | 60 | 30 |
| Peak transport frames | 1 | 1 |
| Sum of Wasm operation ceilings | 8,289 | 3,479 |
| Calls | 9 | 5 |
| Logical owner steps for success | 162 | 66 |
| Logical owner peak cells for success | 44 | 20 |
| Owner frames | 2 | 2 |

The right column uses the three actual input lengths, 12 bytes, six
decoded words and six report words. Both Wasm figures are ceilings.
Transport steps add across calls and borrowed cells become available
again. Owner accounting is separate. The same guest implements the
logical append and transports its result. Adding the two step counts
would charge parts of the same work twice.

The worker needs at most `k+3` credits. Each distinct payee can cost one
query. The other three cover decoding, the private report and the final
owner offer. A missing limit stops the lookup. A declined offer still
costs a credit. An empty valid report can succeed without growing the
audit, so unchanged contents alone cannot distinguish refusal from
successful publication.

The [guest ceilings](../../../Proofs/BatchOperations.lean) for the three
lengths are `58*b + 49`, `34*m² + 123*m + 148 + 31*min(256,floor(2*m/3))`
and `23*t + 362`. Substitute the bounds above for a quote before decoding.
For an **exact** length above 2,560 bytes no encoding of at most 512
words can fill the message. [Only the decoder can run](../../../Proofs/BatchForecast.lean).
Its quote and one credit suffice. If the last group is truncated, the
decoder spends no credit. A complete oversized message spends one. The
host can skip the policy snapshot in either case.

This is why a one-byte increase from 2,560 to 2,561 lowers the reservation
from 9,150,511 operations to 148,587. For an upper bound on length alone,
the shorter, more expensive case must still be covered.

## How the host gets a quote

[The planner](budget.mjs) runs a [Lorenz word function](../../../examples/compiler/batch-quote.lorlib)
compiled to a 1,498-byte module. It asks for eight numbers per candidate,
three transport dimensions, three owner dimensions, calls and guest
operations. The host checks ranges before converting arguments to
words. [The byte proof](../../../Proofs/BatchQuoteSweep.lean) covers every
wire length from 0 to 13,104 and audit length from 0 to 4,096 for all
three candidates. The [arithmetic proof](../../../Lorenz/Proof/Natural.lean)
rules out wraparound in the price calculation on those inputs.

[Optimizing all eight calls together](../../../docs/Compiler.md#budget-several-calls-to-one-word-function)
limits one complete quote to 1,248 source steps and 576 guest operations.
Count this separately from execution. Planning across three
eligible candidates can take three quotes. The worker checks its own
quote again when called. Compilation, certification, module loading and
the JavaScript comparisons are host work.

From a checkout with WABT, `python3 -B experiments/review/batch/meter_quote.py`
counts the instructions in eight calls for each of 150 quotes. Both
binaries agree with the host. On the 12-byte request with Rows, the
635-byte default module uses 808 operations. The installed module
uses 550 operations while its one-call ceiling rises from 126 to 130.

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

## Replace the policy under a target limit

Run `node experiments/review/batch/providers.mjs` with the same
`LORENZ`. The host keeps the client, decoder, owner and callbacks fixed.
`selectPolicy` compares each certified module bill with the host's
installation limits in order of increasing worst-case work.

| Installation limit | Choice | Module bytes | Maximum operations | Control depth |
| --- | --- | ---: | ---: | ---: |
| Depth 7 | [Original](../../../examples/plugins/allowance.lorlib) | 881 | 8,983,956 | 7 |
| Depth 8 and 8 million operations | [Fast](../../../examples/plugins/allowance-fast.lorlib) | 894 | 7,935,380 | 8 |
| 3.4 million operations | [Rows](../../../examples/plugins/allowance-rows.lorlib) | 1,043 | 3,396,780 | 11 |
| Depth 7 and 8 million operations | No candidate fits | | | |

`planBatch(bytes, audit, grant, target)` also checks the caller's grant.
It selects the lowest guest operation ceiling for that length among
candidates that fit both constraints. For the twelve-byte example with
three audit words, all three spend five credits and leave the same audit.

| Policy | Steps reserved | Peak cells | Guest operations reserved | Steps for policy on six decoded words |
| --- | ---: | ---: | ---: | ---: |
| Original | 4,414 | 60 | 8,289 | 1,101 |
| Fast | 3,262 | 60 | 7,713 | 813 |
| Rows | 2,434 | 48 | 4,801 | 577 |

[Record views](../../../docs/PluginRows.md) let the third provider
work in complete pairs. On an empty message with an empty audit it
needs 220 steps and 583 guest operations. Fast needs 224 steps and
559 operations. A grant of 220 steps and 559 operations admits none.
[The selection theorem](../../../Proofs/BatchChoices.lean) checks both
optimality and refusal within these three candidates. The objective is
a certified ceiling. The fastest execution can depend on [input order](../policy-control/README.md).

The compiler checks the interface and resource limits on `--replace`.
[An additional proof](../../../Proofs/AllowanceContract.lean) requires
the same ordered queries, reports and refusal behavior whenever the
policy is funded. [The worker](../../../Proofs/BatchPolicy.lean)
then preserves the receipt for every input and prior memory whenever
the policy gates agree. Paying 813 steps on the six-word batch admits
Fast and denies Original after the decoder spends one credit.

## Try a cheaper incorrect policy

Run `node experiments/review/batch/replacement.mjs` with `LORENZ` set
as above. The script changes the remaining balance to zero. It passes
the ordinary interface check and costs 571 steps at six words, six
fewer than Rows. A direct call offers `[501,3200,0,733,1200,0]`.
The correct third word is 300.

[The deployment check](deploy.mjs) rejects this image. It compares
SHA-256 checksums of the compiled modules with the known builds before
use. [Tests](run.py) compare the actual images byte for byte with
the inputs to the proofs. This assumes a trusted installation, including
the checksum list. A new correct implementation also needs its proof
and a new entry. A price alone gives no such data guarantee.

## What the check covers

For each provider, the 45 fixed requests and 128 generated requests (seed `0x2b1d703a`)
compare audit contents, offers, policy reads, credits, stage grants,
outcomes and owner receipts. Cases include malformed tails, a wrapped
control sum, a missing limit, cancellation, one unit short on each
source axis, all 256 keys, and an exact fill of the 4,096-word audit.
The run produced 41 accepted requests. The other 132 left the audit
unchanged. The model checks the guest ceiling selected for each stage
against its certificate. It does not predict instruction counts.

[Replay the same binaries](../../compiler/talos/README.md) over 42
fixed requests per provider in Node, Talos and WABT. This part runs
in a checkout and checks 273 actual guest calls. The maximum-size case and JavaScript
exceptions stay in the Node run.

## What is proved

The [decoder](../../../Proofs/VarintRoundTrip.lean),
[lookup](../../../Proofs/AllowanceBytes.lean) and
[owner](../../../Proofs/BatchAppendWire.lean) have separate checked
boundaries. In a checkout, [`Batch.sent_iff`](../../../Proofs/Batch.lean)
combines the emitted modules. For a given report, delivery is equivalent
to all of the following.

- The wire is canonical, its word list is a valid batch and each
  distinct payee has enough allowance in the supplied snapshot.
- The report gives the correct balances in order and fits the audit.
  At least one credit remains after the two private transfers and queries.
- All three source gates admit, the owner can fund a successful write,
  and the external sink accepts that report.

[`Batch.budget`](../../../Proofs/BatchBudget.lean) bounds the source
quotes and credits on all paths. [`BatchMeter.checked`](../../../Proofs/BatchMeter.lean)
relates guest instructions, memory watches and receipts to the modeled
schedule. [`Example.frontier`](../../../Proofs/BatchExample.lean) proves
the four decisions in the table for any previous memory contents.

[The combined account](../../../Proofs/BatchAccount.lean) covers every
path for each provider. For messages up to 13,104 bytes, funding each
reached stage and reserving the forecast owner grant and calls reduces
delivery to the format, policy, audit space and sink conditions above.

The JavaScript driver is tested against that schedule. Each module has
its own one-page memory. A stage gets a fresh source grant and the
remaining credits. Earlier callbacks stay charged on later failure.
The owner grant separately pays for staging both dense arrays, planning
and appending. The reported staging steps are included in that grant.

The reference driver compacts each accepted audit, reports the number
of words copied and stages it afresh next time. The host supplies input
bytes, manages the snapshot, caches instances and copies payloads. The grants do not bound this host work, the sink's
runtime, or any external effects before a sink throws. The proof models
a synchronous Boolean sink. The Node tests also cover a throwing sink.
The modeled schedule assumes a host that stages the reported data,
supplies the stated grants and accepts both internal transfers.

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
