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

The [compiled worker](../experiments/review/batch/README.md) reproduces
the boundary. A conventional model predicts the same outcomes in 173
tests. [The delivery theorem](../Proofs/Batch.lean) joins the three
emitted modules under a modeled host. The JavaScript schedule is tested
separately, including [42 cross-engine requests](../experiments/compiler/talos/README.md).
The [length forecast](../Proofs/BatchForecast.lean) lets the host reserve
before it reads the payload. The remaining composition question is how
much can be recovered from a provider's interface alone.

[A metered C implementation](../experiments/review/policy-control/README.md)
matches both policy providers on 148 requests. Its mutable table uses
fewer Wasm instructions on all four measured workloads. It can also
reserve enough visits before any import. In all three guests an external
instruction cutoff can trap after publication. The test for Lorenz is
whether the compiler can check that advance reservation again after an
implementation changes, including a change to the grouping algorithm.

## Work in order

| Milestone | Evidence needed to move on |
| --- | --- |
| 1. Binary data | Check a canonical variable-length integer codec against the emitted Wasm. Prove round trips for all fitting batches. Reject truncated, redundant and overflowing input before publication. Locate the last byte that fits one page. |
| 2. A working reference | Run the worker and a conventional implementation on identical batches. Vary one grant at a time. Compare outputs, snapshot reads, calls, denials and recovery. Account for every handoff the host implements. |
| 3. Public data contracts | Require a successful append to preserve the old prefix and copy the source exactly. Require rollback on refusal. Reject a provider copying zeros even when its resource bill fits. Check both providers and a caller of the procedure. |
| 4. Reusable record processing | Replace parity counters and numeric field offsets with checked record views. Price complete visits. Reject a partial final record before querying. Keep the feature if it reduces errors, code or reservations in two independent programs. |
| 5. One checked request | Compose grants, retained storage and delegated credits through validation, lookup, append and publication. Prove a condition for delivery as well as an upper bound. Check the guest limits independently against each module. Move host sequencing into checked code or state exactly what the host must do. |
| 6. Independent reproduction | Give a fresh author a pinned download, a contract and a short task guide. Freeze unseen inputs and scoring first. Record first-attempt predictions, time to a working change, failures and counterexamples. Repeat with a second workload. |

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
