# Roadmap for a checked application

**What can a caller count on after it pays for a call?** For guest
instructions alone, we now favor checking the compiled Wasm directly.
Keep Lorenz as the place to express and prove stronger contracts about
ownership, refusal, observable results and the balance left to the next
call. A host might meet its own needs with fuel and deferred publication.
We need evidence for what the additional guarantees buy.

## What changed the direction

Five payment authors [estimated smaller C reservations](../experiments/review/suppliers/RESULTS.md#five-manual-c-estimates)
than Lorenz certified at 256 payments. Could we recover such a bound
from the bytes without trusting the author?

We [froze two analyses](../experiments/review/ceilings/RESULTS.md) and
tested them on eight unchanged C payment policies and four new AI
submissions. Both methods priced all eight policies below Lorenz at
**all 513 lengths**. Both priced two of four new submissions. The
single permitted follow-up priced all four at the cost of about
15 minutes of analysis across the full study. The two warehouses were
one binary. The primary result missed the precommitted threshold.
We changed our engineering priority on the combined evidence. It
gives us no general result about C or human demand.

The comparison used experimental analyzers. A separate
[proof on literal module bytes](../experiments/compiler/ceilings/README.md)
lets a solver propose how many instructions to leave at the next loop.
Lean checks that every path pays the next balance. Even a refusal,
a trap or an interrupted host call consumes instructions. A bound
alone cannot promise that the guest will produce a useful result.

## What the supplier trial changed

Eight independent AI sessions each wrote the same payment policy in
Lorenz and C. In the [frozen trial](../experiments/review/suppliers/RESULTS.md)
all eight Lorenz programs fit the client's prices and carried checked
guest ceilings. All sixteen implementations passed the test oracle.
Only two Lorenz programs installed with `--fit --same`. Both produced
the reference bytes. Six used other algorithms. They fit the old
budget but the checker could not prove matching behavior.

The decision was set [before opening submissions](../experiments/review/suppliers/README.md#decision-before-opening-submissions).
Lead with resource ceilings. Keep behavioral replacement available
where the proof succeeds. Stop the planned review-time comparison.
There is no evidence here that a human can review a supplier faster.

C used fewer guest instructions on every one of the 48 paired
workloads. Lorenz supplied an independently checked ceiling for each
length. Both facts matter. In 23 of 48 Lorenz observations the ceiling
exceeded ten times the work. The same amount of input can encode
one payee or 256. A safe length-only bound must cover both.

Keep the language core general. Focus on one validator that can make
a host call. Keep [exact prices for closed pools](Model.md) as a
separate research result. Defer further GPU work, new owner features,
special cases for these eight programs and tuning a fixed list of
grouping algorithms.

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

1. **Turn the Wasm result into a reusable guarantee.** Check proposed
   instruction balances against the exact deployment bytes.
   [The first engine check](../experiments/compiler/ceilings/WABT.md)
   covered 44 loop back edges across ten distinct images. Recover a
   price as a function of the public length so a small request can
   leave capacity for the next call. Measure proof time and slack on
   a new workload. Keep the original trial scores frozen.
2. **Reduce the trusted instruction model.** Independent decoders
   [check direct admission](../Lorenz/Plugin/Prefix.lean) and
   [pipeline admission](../Lorenz/Plugin/Pipeline/Admission.lean).
   A short grant returns before any load, store or import.
   [Whole functions](../Lorenz/Plugin/DirectDispatch.lean) now have
   instruction proofs for direct word guests with the default publication
   port. [Lookup guards](../Proofs/AllowanceRowsQueries.lean) cover individual
   sites in the payment guest. Its pipeline helpers still use a structured
   model. Stop feature work on any mismatch with
   the [independent engines](../experiments/compiler/talos/README.md).
3. **Find a host that needs completion before it starts.** A simpler host
   can read a private snapshot and defer durable effects until the guest
   returns. A cutoff then wastes work, but need never publish a partial
   result. Compare that approach with advance admission on an outside
   host's existing workload. Measure completed requests, wasted work,
   reservation slack, host costs and which effects can actually be
   deferred. An [earlier experiment](../experiments/review/pipeline/RESERVATIONS.md)
   found few recoverable requests when steps and cells were both tight.
   A loose ceiling alone is insufficient evidence to change admission.
4. **Separate the research question.** For programs where memory refusal
   changes the algorithm, a host may need the least grant that works at
   each size, including sizes where more space costs more work. Preserve
   the exact semantics and look for real consumers of that information.
   If a simpler host covers the validator case, prioritize this research
   over adding features to the plugin language.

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
