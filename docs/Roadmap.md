# Roadmap for a checked application

**Can a host accept an unfamiliar implementation with less review than
a conventional metered Wasm plugin, while preserving the service the
caller bought?** A host needs to predict admission, what a supplier can
publish, which calls it can attempt and how much budget comes back.

Use a replaceable validator as the first application. Keep the language
core general. The first test of a new feature is whether it removes a
real obstacle to writing, checking or installing such a validator.
[Exact prices for closed pools](Model.md) remain a separate research
result. Defer further GPU work, new owner features and tuning over a
fixed list of algorithms until the replacement test can distinguish
what they would buy.

## First test, a warehouse handoff

The [first eight pairs](../experiments/review/booking/RESULTS.md)
all completed their handoffs. Only one supplier changed the scan
structure. The pilot was inconclusive under its original decision rule.
The following results come from developing the checker **after seeing
these programs**. They measure coverage on known cases.

| Check | Unchanged combinations accepted, out of 64 |
| --- | ---: |
| Compare each supplier's published price with each client's | 12 |
| [Prove the old price from the supplier's checked body](Fit.md) | 61 |
| Require the same price and [matching offers](PluginReplacement.md#require-identical-behavior-on-every-input) | 61 |

Run `python3 -B experiments/review/booking/fit.py ./lorenz` in a download.
A supplier that validates before processing originally left five affordable
combinations unproved. The [general check](../Lorenz/Stream/Fusion/Recognize.lean)
now accepts all five. [Both images of the fourth pair](../Proofs/Booking.lean)
agree on delivery even though a late error can leave different private output.
The three remaining refusals are necessary. At 24 low-stock bins the
same supplier's work [exceeds those three client budgets](../Proofs/BookingRefusals.lean).

## The demonstration

Use a worker that checks synthetic payments against a read-only snapshot.
It decodes pairs of unsigned integers from a binary message, checks a
control total, groups repeated payees, looks up their limits and appends
the accepted report to an audit buffer. The host can decline publication.
No money moves.

Run `LORENZ=./lorenz node experiments/review/batch/window.mjs` in the
download. On four fresh bytes the caller knows there can be at most
two distinct payees. Give the owner 47 steps, 20 cells and two frames.
For two payees it can start a write but cannot finish it. Withhold one
cell and the owner can guarantee a reply. It writes the one-payee
report or returns a storage refusal with nine steps refunded. With 66
steps both writes fit.

The [compiled solver](../examples/compiler/batch-window.lorlib) chooses
the largest safe cell grant **before seeing the payload**. The
[composition proof](../Proofs/BatchRespond.lean) connects the two
quotation binaries to delivery for each checked policy. Its guarantee
covers every report size up to the bound. A caller who knows the
exact payload can sometimes do better. See [the trace and assumptions](../experiments/review/batch/README.md#choose-a-grant-that-guarantees-a-reply).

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
| Do calls compose? | The [compiled worker](../experiments/review/batch/README.md) matches a conventional model in 173 cases for each of four policies. [Another engine](../experiments/compiler/talos/README.md) replays 42 requests per policy. | The host stages messages, owns the snapshot, accepts private transfers and implements the sink. |
| Can a replacement silently corrupt an append? | The [interface](../lib/append.lorlib) requires the old prefix followed by the source in order. A provider copying zeros fails the contract. | This covers the specified append. An arbitrary price-compatible stream can still compute a different function. |
| Can the host decide before reading the payload? | [The account](../Proofs/BatchAccount.lean) bounds the request, including failed queries, and proves when a funded request publishes. The [planner](../Proofs/BatchChoices.lean) minimizes the guest operation ceiling under installation and request limits. | Three candidates suffice for this objective. A fourth has [provably higher or equal costs](../Proofs/BatchSlots.lean). Their [functional contract](../Proofs/AllowanceContract.lean) is a Lean proof separate from the ordinary replacement check. |

[A metered C implementation](../experiments/review/policy-control/README.md)
matches all four policies on 150 requests. Its mutable table uses fewer
instructions than Lorenz on three of six workloads. The
[two-slot provider](../experiments/review/batch/README.md#when-two-payees-dominate)
wins on the other three. On 256 alternating payments, changing only the
last payee reverses the winner while the advance quotes stay fixed.

C can reserve enough visits before any import too. In all five guests
an external instruction cutoff can trap after publication. Test whether
a caller can rely on the same advance decision after an algorithm
changes, and what work it takes to establish that guarantee.

## Next decisions

1. **Test the limits of the installer.** The [payment worker](../experiments/review/batch/README.md#install-a-supplier-outside-the-fixed-list)
   now accepts an unlisted supplier. [One proof](../Proofs/AllowanceInstall.lean)
   transfers the reference contract to any successful strict installation.
   Two builds of one calibration supplier pass. Four affordable variants
   corrupt a balance, refuse a valid request, reorder queries or repeat a
   query. All four fail the strict check. A scan that agrees on 135 tests
   also fails it. Separate price failures from missing proofs, and use
   [lookup observations](PluginLookup.md#compare-lookup-receipts-for-one-message)
   to find concrete discrepancies.
2. **Check the instruction model in parallel.** The [direct plugin proof](../Lorenz/Plugin/Prefix.lean)
   covers entry through admission. A short grant returns before any load,
   store or import. The [warehouse replay](../experiments/compiler/talos/README.md#distinguish-admission-from-validation)
   agrees on operation and stack costs. Extend this to pipeline admission,
   then to loops, updates and publication. [Current certification](PluginCompiler.md#what-the-checker-proves)
   still relies on the correspondence between the recognized sequences
   and their execution by an engine. A mismatch takes priority over features.
3. **Try suppliers the checker has never seen.** Before collecting new
   solutions, freeze the client, contract, compiler, tests and scoring rule.
   Aim for eight correct implementations spanning at least four distinct
   algorithms. An initial target is six installations without supplier or
   client edits, custom proofs or a list of approved supplier hashes.
   Include wrong balances, unconditional refusal, stale data, extra queries
   and work beyond the grant as negative controls. Accepting any one
   of them invalidates the claim for that contract.
4. **Compare review effort.** Give a conventional C or Rust implementation
   the same opportunity to reserve before touching data. Record reviewer
   time, code inspected, edits required, installation and host work, and
   reserved versus used resources by workload. Involve an outside author
   with an existing validation task. A trial with AI authors alone cannot
   establish how much time a human reviewer saves.

If the automatic checker only accepts near copies, narrow the claim to
checked resource ceilings. If conventional review is equally reliable
and cheaper, keep the exact cost semantics as the research result and
reconsider the deployment goal. A large gap between a ceiling and actual
work is a reason to test staged admission before optimizing the planner.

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
