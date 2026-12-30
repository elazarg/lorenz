# Roadmap for a checked application

**Can a reviewer predict what a service will deliver, when it can refuse
and what resources the caller gets back, before running an unfamiliar
provider?** Test that prediction on compiled code after a replacement.

## The demonstration

Use a worker that checks synthetic payments against a read-only snapshot.
It decodes pairs of unsigned integers from a binary message, checks a
control total, groups repeated payees, looks up their limits and appends
the accepted report to an audit buffer. The host can decline publication.
No money moves.

Run the **same binaries** on fresh inputs. Find a grant under which the
worker can afford to report a storage refusal. Give it one more cell and
show it now lacks the steps to finish the write. Then fund the write.
For each case predict the outcome, report, calls spent, retained capacity
and remaining grant. Repeat with a replacement and an unchanged client.
Someone with only the public contract should be able to reproduce the
predictions.

The [two-owner example](OwnerAppend.md) already shows the local boundary.
With three destination words and two source words, 27 steps and 12 cells
pay for a refusal with five steps returned. At 13 cells, success needs
34 steps. [Typed lookups](PluginLookup.md) already account for each
query and attempted publication. The open question is how much of the
whole service a client can certify from interfaces alone.

## What works now

| Question | Evidence | Boundary |
| --- | --- | --- |
| Can it handle real binary data? | The [codec proof](../Proofs/VarintRoundTrip.lean) covers round trips through emitted modules. A [second program](PluginRows.md) turns RGB triples into RGBA pixels up to the last byte of a Wasm page. | One page per module in these deployments. |
| Do calls compose? | The [compiled worker](../experiments/review/batch/README.md) matches a conventional model in 173 cases for each of three policies. [Another engine](../experiments/compiler/talos/README.md) replays 42 requests per policy. | The host stages messages, owns the snapshot, accepts private transfers and implements the sink. |
| Can a replacement silently corrupt an append? | The [interface](../lib/append.lorlib) requires the old prefix followed by the source in order. A provider copying zeros fails the contract. | This covers the specified append. An arbitrary price-compatible stream can still compute a different function. |
| Can the host decide before reading the payload? | [The account](../Proofs/BatchAccount.lean) bounds the request, including failed queries, and proves when a funded request publishes. The [planner](../Proofs/BatchChoices.lean) minimizes the guest operation ceiling under installation and request limits. | Three checked policies. Their [functional contract](../Proofs/AllowanceContract.lean) is a Lean proof separate from the ordinary replacement check. |

[A metered C implementation](../experiments/review/policy-control/README.md)
matches all three policies on 150 requests. Its mutable table uses
fewer Wasm instructions on all six measured workloads. It can also
reserve enough visits before any import. In all four guests an external
instruction cutoff can trap after publication. The useful distinction
to test is whether a caller can rely on the same advance decision after
an algorithm changes, and what work it takes to establish that guarantee.

## Next decisions

1. **Can someone else design the contract?** Four fresh AI sessions
   [passed two guided tasks](../experiments/review/reproduction/RESULTS.md)
   on the pinned download, including 22 predictions. Both pairs wrote
   almost identical programs. Try a new application where authors must
   choose the contract and handle a replacement on their own.
2. **Can admission itself be cheap and predictable?** The worker now
   runs [compiled prices](../Proofs/BatchQuote.lean) and checks the
   [deployment](../experiments/review/batch/README.md#try-a-cheaper-incorrect-policy).
   [Optimizing all eight calls](Compiler.md#budget-several-calls-to-one-word-function)
   cuts the ceiling from 830 to 576 operations per candidate. This can
   still cost more than a short request. Test sharing work across
   candidates and account for installation separately.
3. **Which language feature earns its cost?** A [grouping experiment](../experiments/review/grouping/README.md)
   beats the C control on 256 distinct payees, loses on 16 cycling keys
   and reserves 83,958 steps for a six-word message. The record scan
   needs 577. Try pricing nested scans by the available records and
   updating named fields on pending output. Require a benefit on the
   device telemetry workload too. Compare proof effort, program size,
   grants and measured instructions before choosing a default.

## What counts as evidence

- **Resource guarantees.** State the quantifiers. A ceiling must hold
  for every admitted input and allowed host reply. An exact receipt is
  for one execution. A delivery promise must rule out a provider that
  always refuses. Keep [source steps and cells](Prices.md), physical
  Wasm resources and host work separate. A source step has no fixed
  duration.
- **Compiler feedback.** Carry bounds through lowering. Let the target
  search for a version that fits the page, operation and stack limits.
  Check the submitted bytes independently. Include a case where a
  cheaper source implementation costs more on the target and one where
  no checked version fits.
- **Controls.** Replay with another Wasm engine and compare with a
  conventionally metered worker under the same inputs, snapshot and
  publication rules. Report which outcomes can be predicted in advance,
  how much is overreserved, the code needed to enforce each promise
  and where costs move into the host. Publish failures and small
  counterexamples. If the simpler solution gives the same guarantees
  with less work, use it.
- **Limits.** Host callbacks can be expensive or fail. Their behavior,
  timing and durable external effects require explicit assumptions.
  See [verification](Verification.md) and [related work](Research.md)
  for the boundaries of any comparison.
