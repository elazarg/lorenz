# A tour of Lorenz

Every command and result in one long read. For the short version start at
the [README](../README.md). Run the commands from the repository root.

[Model](Model.md) · [Named quotas](Quotas.md) · [Libraries](../lib/README.md) · [Lorenz libraries in Lean](Lean.md) · [Research goal](Goal.md) · [What each command proves](Verification.md) · [Hand pricing](Portable.md) · [Label press pilot](../trials/02-handoff/REPORT.md)

Lorenz checks how much a program needs and what it delivers. A request for
storage can return a charged refusal. The caller keeps the original
array and can release other storage, retry, or return the unfinished
work. A pool can require an exact result across **every larger storage
allowance**, even when the path changes.

The checker examples run from the unpacked download or a source
checkout. To run the Lean examples and tests, use a checkout with
Lean 4.37. No other Lean packages are needed. The [price table and expression grammar](Prices.md)
cover helpers, kernels, streams and pools.

```sh
if [ -x ./lorenz ]; then
  lorenz=./lorenz
else
  lake build
  lorenz=.lake/build/bin/lorenz
fi
"$lorenz" explore examples/ingest.lor 7
"$lorenz" require examples/ingest.lor 56 2 --drops 99 - 11,23,31
```

```text
minimum for cells>=7 draw=56 frames=2
cells=7..8 draw=49 work=49 peak=7 frames=2 drops=[[99],[42],[11,23]]
cells=9..10 draw=56 work=56 peak=9 frames=2 drops=[[99],[],[11,23,31]]
cells=11..inf draw=46 work=46 peak=11 frames=2 drops=[[99],[],[11,23,31]]
```

Seven cells suffice to return safely. Nine are needed to guarantee
delivery of sample 31 and retirement of packet 42. At eleven cells the
first attempt succeeds and saves ten steps. With a 50-step draw a larger
pool can turn an admitted call into a rejected one.

## Compile a checked pool

Search for a [WebAssembly implementation](Compiler.md) that
fits a target budget. Check the actual bytes against the source and
run them with Node.

```sh
out=$(mktemp -d)
"$lorenz" target examples/ingest.lor
"$lorenz" compile examples/ingest.lor "$out/ingest.wasm" --ops 18 --stack 2
"$lorenz" certify examples/ingest.lor "$out/ingest.wasm" --ops 18 --stack 2
node tools/run.mjs "$out/ingest.wasm" 56 9 2
```

The target budget counts WebAssembly instructions and live operands.
The input still grants 56 Lorenz steps, nine cells and two Lorenz frames. The
binary checker preserves admission and every event on admitted paths.

## Delegate part of a resource

Give a procedure two calls out of five. It can split those two, spend
them, or return unused calls. A replacement has the same limit. A
separate `spends` promise specifies an exact debit or an inclusive range.
With `--allow`, the runner can cap the pool’s initial grants independently
of the author. The [quota guide](Quotas.md) walks through the syntax,
prices and [message worker](../examples/quotas/retry.lor).

```sh
"$lorenz" portable examples/quotas/delegate.lor
"$lorenz" funding examples/quotas/delegate.lor --allow Calls=5
"$lorenz" portable examples/quotas/exact.lor --spends Calls=1
"$lorenz" portable examples/quotas/batch.lor --allow Credits=801 --spends Credits=0..800
"$lorenz" require examples/quotas/batch.lor 2260 1 --spends Credits=800
"$lorenz" explore examples/quotas/retry.lor 0
"$lorenz" portable examples/quotas/pair.lor --allow Calls=2 --suffix 17,23 --spends Calls=2
"$lorenz" require examples/quotas/pair.lor 46 2 --drops 17,23 --spends Calls=2
"$lorenz" require examples/quotas/retry.lor 47 1 --spends Calls=1..2,Slots=0
"$lorenz" interface examples/stock/stock.lorlib --resources
"$lorenz" portable examples/stock/line.lor --allow Boards=3,Chips=5 --spends Boards=2,Chips=4
"$lorenz" portable examples/stock/receipts.lor --suffix 17,17 --spends Boards=2,Chips=4,Calls=2
"$lorenz" require examples/stock/receipts.lor 85 1 --drops 17,17 --spends Boards=2,Chips=4,Calls=2
```

The delegation and exact-payment clients have the same budget. The first
interface permits zero to two calls. Its selected provider spends one.
The second fixes the debit at one by promising the returned balance.
The [log](Quotas.md#budget-a-whole-log) limits 200 attempts to 800
credits. Its selected provider needs 387 cells for all 200 writes.
In [assembly](Portable.md#price-a-production-line),
the procedure needs two different resources at once. The
[proof](../Proofs/Stock.lean) shows that every conforming implementation
takes a complete kit or returns all the parts.

The [two-message wrapper](../examples/quotas/pair.lorlib) charges only
for the prefix it delivers. If it charges one call for `[17,23]`,
the log must gain exactly `[17]`. This follows from its
[public promises](Quotas.md#what-a-payment-buys) for every
conforming replacement. The [session proof](../Proofs/Session.lean)
covers any number of requests.

The [receipts client](../examples/stock/receipts.lor) combines both libraries.
Prepare two positions in the log, assemble two kits and pay for two
receipts. The [source proof](../Proofs/Receipts.lean) fixes the grants,
imports and header. Every conforming pair of providers fits 120 steps,
25 cells and one frame, spends two boards, four chips and two calls,
and finishes with the array `[17,17]`. The [`--suffix` check](Quotas.md#which-drops-count)
permits earlier private arrays. The `--drops` check fixes the whole list.
The current estimator also proves admission at 23 cells.
With the supplied providers, eight cells suffice to deliver both 17s at
85 steps. The [calculation](Portable.md#send-one-receipt-per-kit)
explains the difference.

The [experiment report](../experiments/quotas/REPORT.md) includes the failed
predictions, separate reference models and [language survey](../experiments/quotas/SURVEY.md).
The [sampler exercise](../trials/03-sampler/README.md) is ready for an
independent author. Its reference solution is a calibration. Claude Opus 5.6
[passed it in ten of ten runs](../trials/03-sampler/runs/opus-5.6/RESULTS.md).

## Use a library

The [library catalogue](../lib/README.md) lists the public contracts and
input assumptions. Import a file by its path relative to the caller.
For instance, [the codec client](../examples/codec.lor) starts with
`use "../lib/codec.lorlib";`. Its in-place encoder costs at most
`9*n + 1` steps for `n` samples. Inspect the bound and run the client
with the built checker.

```sh
"$lorenz" interface lib/codec.lorlib
"$lorenz" price lib/codec.lorlib encode 8
"$lorenz" trace examples/codec.lor 1000 64 2
```

Use `lorenz interface` to see call signatures, prices, public observations and
exit guarantees without the private representation. Add `--resources`
for the fixed cell range, array presence and possible quota names of
each public owner type. A [declared budget](Modules.md#publishing-a-price)
can keep the same price across different implementations. The
[portable worksheet](Portable.md) shows how to compose those prices.

[Sorted insertion](../examples/insert.lor) shows an owning procedure that
can refuse growth. When the input has spare capacity its contract
guarantees success and a result one word longer. On refusal,
[`ensures xs.right.contents == xs.contents`](Postconditions.md#preserving-initialized-words)
guarantees the original words in order for every input and pool size.
A [companion Lean proof](Refinement.md) checks the library source
and proves the exact result on success for every sorted input.

The [stack client](../examples/lib/stack-replace.lorlib) proves that a pop
from a nonempty stack makes room for the next push. It can reason
about the sealed stack through two measures and a named sequence. The
[pool](../examples/stack.lor) checks the values separately.

To inspect the Lorenz declarations alongside the Lean proofs for stack,
insertion, merge and [encoder progress](Resumption.md#counting-funded-resumes),
run the [library law report](../examples/LibraryLaws.lean)
after building. A client relying on a Lean law also needs that law proved
for the selected replacement. The [proof examples](../examples/ProofCases.lean)
show how to inspect a procedure with `#lorenz_cases` and prove its behavior
with [Lean](Lean.md). See [Duet](Lean.md#compose-procedure-laws) for a proof across three Lorenz files.

```sh
"$lorenz" check lib/stack.lorlib
"$lorenz" check examples/stack.lor
lake env lean examples/LibraryLaws.lean
lake env lean examples/ProofCases.lean
```

## Write and replace a library

[Telemetry](../examples/telemetry.lor) imports a procedure that records
nonzero samples. Its header requires all three arrays at drop, including
a report of the first logged sample and the count of missed writes.

```v
pool steps 71 cells 13 frames 2 delivers ([4,0,8,15], [4,8,15], [4,0]) {
```

```sh
"$lorenz" check examples/telemetry.lor
"$lorenz" trace examples/telemetry.lor
"$lorenz" relink examples/telemetry.lor examples/lib/record.lorlib examples/lib/record-compact.lorlib
```

The alternative provider saves one frame and preserves delivery. The
[sample-log experiment](Log.md) also includes a provider that always
refuses and one that writes the wrong word. Both meet the published
resource limits. Relinking rejects both on the client's data promise.

The [batch library](../examples/batch/README.md) demonstrates how to
promise progress. Two implementations book records and offsets in
opposite orders. A caller sees only the amounts on the sealed batch.

```v
proc reopen(Batch job) returns (array records, (pending | array) index)
    ensures index.left when job.offsets >= 2
    ensures index.left.width >= 2 {
  call abandon(job) as (records, index);
  issue index 2;
}
```

The first clause rules out refusal when the batch owns enough offset
slots. The second bounds the reservation on every success. Both hold
for every input and every free-cell allowance. A caller can use these
facts without opening the batch.

```sh
"$lorenz" check examples/batch/recover.lorlib
"$lorenz" portable examples/batch/recover.lor
"$lorenz" require examples/batch/recover.lor 26 4 --drops - 42,42
```

The portable budget covers calls to any conforming procedure provider.
The last command checks delivery using the actual implementation.

| Guide | Examples |
|---|---|
| [Named pools, linear types and procedures](Pool.md) | [Preparing storage](../examples/prepare.lor), [transferring a ticket](../examples/ticket.lor), [resumable delta encoding](../examples/segmented-delta.lor) |
| [Resuming and cancelling suspended work](Resumption.md) | [A yield that changes the next price](../examples/drain.lor), [proving two turns](../examples/lib/drain-two.lorlib), [pairing two readers](Resumption.md#pair-two-readers) |
| [Procedure postconditions](Postconditions.md) | [Opaque batches and guarded retries](../examples/batch/recover.lorlib) |
| [Portable admission](Modules.md#portable-admission) | [Replacing a dependency inside a wrapper](../tests/Imports.lean) |
| [Word helpers and exact result promises](Scalar.md) | [Digit scores](../examples/words.lor) |
| [Array loans and checked positions](Loan.md) | [Codec](../examples/codec.lor), [selection sort](../examples/selection-sort.lor), [edit distance](../examples/distance.lor) |
| [Streams, cursors and atomic writes](Stream.md) | [Frame escaping](../examples/framing.lor), [two-reader merge](../examples/merge.lor), [gather](../examples/gather.lor) |
| [Modules and provider replacement](Modules.md) | [Sample log](../examples/log/client.lor), [compact archive](../examples/log/compact.lor) |
| [Larger compositions](../examples/graph/README.md) | [Kruskal](../examples/graph/kruskal.lor), [online median](../examples/median.lor), [priority queue](../examples/queue.lor), [journal](../examples/journal.lor) |
| [Structural notation for the core](Source.md) | [Saved words](../examples/saved.lor), [booking](../examples/booking.lor), [repeated growth](../examples/grow.lor) |

## Inspect a reservation

The structural frontend makes each move explicit. It shares the typed
storage interpreter and admission rules with named pools.

```sh
log=examples/sample-log-buffered.lor
"$lorenz" trace "$log" 33 9 2
"$lorenz" verify "$log" 33 7 2 41,52
"$lorenz" verify "$log" 30 10 2 41,52,52,52,52
```

The trace shows the first request missing one cell. Retrying with a
smaller request appends a single 52. The last two lines of data show
the buffers as they are dropped. Both drops count toward the receipt.

```text
reserve 4 -> refused (short by 1)
reserve 1 -> ready
drop length=2 capacity=2 words=[41,52]
drop length=1 capacity=1 words=[9]
grant=33 work=33 cells=7 frames=2
```

The first verification covers **every pool with at least seven cells**.
It guarantees that the first buffer dropped starts with 41 and 52 and
that the entire program finishes within 33 steps and two frames. The
second guarantees four copies of 52 with a larger pool and a smaller draw.

Try lowering the draw or changing the saved word in a copy of the source.
These commands demonstrate two different failures.

```sh
"$lorenz" verify "$log" 31 5 2
"$lorenz" verify "$log" 33 7 2 41,53
```

The first finds insufficient credit at seven cells, although both five and
ten cells work. The second finds a data mismatch at seven cells. The
[language guide](Source.md) describes how to write a program and how
`check`, `verify`, `run` and `trace` differ.

## A guarantee over every conforming provider

[Direct](../examples/sample-log-direct.lor) and
[buffered](../examples/sample-log-buffered.lor) have identical clients. The
buffered provider holds one private cell across a reservation. At nine
cells the direct version delivers four words and the buffered version
delivers one. The client can depend on the following common guarantee.

| Total cells | Sufficient steps | Frames | Possible counts of appended 52s |
|---|---|---|---|
| 5–6 | 33 | 2 | 0, 1, 4 |
| 7–9 | 33 | 2 | 1, 4 |
| 10 or more | 30 | 2 | 4 |

```sh
"$lorenz" demo guarantee log 9
"$lorenz" demo log direct 9 33
"$lorenz" demo log buffered 9 33
```

This table comes from a proof about **any** implementation of the Lean
[append contract](../Lorenz/SampleLog.lean). It takes a buffer of length `n`, a
width `k` and a word `x`. It requires at least one free cell, caps the
opening draw at `n + k + 9` including dispatch and allows one frame.
A refusal must leave the whole buffer unchanged, debit at most nine steps
and occur below the public success threshold. That threshold is one cell
plus the space for a replacement block under the doubling policy, or
just one cell if the buffer already has room. Success appends exactly
`k` copies of `x`. Providers may succeed earlier.

[SampleLog.submit_verified](../Lorenz/Retry.lean) checks the retry against
every result the import allows. [Prog.link_sound](../Lorenz/Contract.lean) then
connects this proof to linked programs. `SampleLog.guarantee` includes
setup, every admission gate and both drops. The always-refusing and
wrong-word implementations both have Lean proofs of nonconformance.
The universal proof concerns the Lean contract and client. The
[`guarantee` command](../Lorenz/Examples.lean) also elaborates both bundled
source programs and checks their actual draw and exact pair of drops at
the requested size. It reads the sources embedded at build time. Use
`verify FILE` or `trace FILE` to check an edited copy.

## Reference experiments

These Lean models isolate particular contracts and prices. The named
programs above also charge their expressions, saved words and helper
calls. For example, the ingest table below applies to the reference
[structural source](../examples/ingest-structural.lor). The named ingest
program has its own table above. `demo guarantee ingest` computes the minimum
draw and checks the three dropped arrays in the structural program.

| Program | Result |
|---|---|
| [Codec](../Lorenz/Codec.lean) | Encoding costs `9*n + 1`, decoding costs `7*n + 1`. Both preserve capacity and undo each other for all 32-bit inputs. |
| [Booking](../Lorenz/Booking.lean) | Returning a ticket preserves the original words and leaves the promised spare capacity. The four-cell client costs 34 steps and three frames. |
| [Ingest](../Lorenz/Ingest.lean) | The exact minimum draw at 8, 9, 10 and 11 cells is 48, 55, 55 and 46. A draw of 55 covers all pools of at least seven cells. |
| [Repeated growth](../examples/grow.lor) | A thousand pushes cost at most 4,002 steps and 3,001 cells. Concrete execution needs 2,036 steps and 1,537 cells. |

```sh
"$lorenz" demo codec encode 8 11,15
"$lorenz" demo booking
"$lorenz" demo guarantee ingest 9
"$lorenz" demo ingest 9 55
"$lorenz" demo ingest-early 9 46
"$lorenz" check examples/grow.lor
```

Early release changes which allocation succeeds. The two ingest programs
are separate experiments. The checker makes no automatic lifetime changes.

## What Lean checks

- [Demand](../Lorenz/Resource.lean) pairs a peak with a signed net debit. For
  successive demands the peak is `max(p₁, n₁ + p₂)` and the net is
  `n₁ + n₂`. Steps, live cells and frames use this same composition.
  A refund can exceed its gate.
- [Prog](../Lorenz/Core.lean) is a typed command language with products, sums,
  counted loops, calls and a parameter for primitive operations. Its
  reference interpreter computes the selected path and exact charges.
  [Prog.admit_iff](../Lorenz/Admission.lean) proves that paying each gate agrees
  with the aggregate demand.
- [Static admission](../Lorenz/Check.lean) [combines two bounds](../Lorenz/LocalPrice.lean)
  at each sequence and loop. One propagates logical sizes. The other
  [composes potential](../Lorenz/AmortizedCheck.lean) across owners, calls and
  loops. Each edit uses the size bound at its entry. A loan can use
  [bounds for its actual arguments](Prices.md#sizes-at-a-call). Releasing
  the last array resets the logical size and potential bounds even with a
  live quota. A buffer's potential is `max(0, 2*len - cap)`. Pending slots
  contribute to logical length. Prepaid credits held by a ticket are
  accounted for separately in the [conservation proof](../Lorenz/Conservation.lean).
- [Verify.sweep_correct](../Lorenz/Verify.lean) covers every larger pool on
  success. On a definite failure it identifies the smallest violating
  size in the requested range. The [interval proof](../Lorenz/Stable.lean)
  shows why the checker can advance to the next possible reservation
  change and stop once all reservations succeed.
- [Profile](../Lorenz/Profile.lean) checks exact uniform funding and compares
  entire drop histories and spending totals across all larger pools. [Require](../Lorenz/Require.lean)
  computes the least sufficient storage for a draw, depth and observation.
- [Procedure ceilings](../Lorenz/Provider.lean) cover all well-typed inputs
  within the declared size. [Stream delivery](../Lorenz/Delivery.lean) proves
  when the payload must be appended and what survives a refusal. An
  [accepted header](../Lorenz/Claims.lean) includes the final resource balance.
- [Per-name conservation](../Lorenz/Ledger.lean) equates each grant with spent
  and returned units. [Portable spending bounds](../Lorenz/QuotaBounds.lean)
  hold through arbitrary conforming procedure changes.

## Scope

[Named command theorems](../Lorenz/SourceClaims.lean) connect a successful
parse of a loaded project to the selected header, body and typed program.
A [complete client in Lean](Lean.md#check-a-complete-client) can
start from a list of source texts and logical import names.
[Structural checking](../Lorenz/Source.lean) starts at the input string.
[Execution receipts](../Lorenz/Evaluate.lean) identify the exact reference result
and event log. [Certified sweeps](../Lorenz/Scan.lean) reuse refusal-free prefixes
that stay unchanged at every larger size. The proofs assume the loaded
files, and give the meaning of source by elaboration. There is no separate
source semantics, proof of the filesystem loader or machine cost model.

A [work allowance](Prices.md#checker-limits) limits evaluation and
symbolic comparison. Exhaustion can leave a valid program unproved.
These limits give no wall-clock or host memory guarantee. Use trusted
source trees.

The named language supports exact word formulas, procedure ceilings,
equality of initialized sequences, bounds on owner measures and exits conditional
on combinations of length, spare capacity, reservation width and quota balances. [Portable admission](../Lorenz/Portable.lean)
uses the procedure contracts at every call in the compiled client.
[Import.substitute](../Lorenz/Imports.lean) also supports hand-written Lean
proofs against abstract imports. [Import.substituteWith](../Lorenz/Refinement.lean)
lets those proofs require additional data laws established in Lean.
Use `relink` to check a named pool's delivery
and concrete budget after changing a provider file. An unannotated pool makes no delivery
promise. `compare` observes array drops and total spending per name. It
can miss differences in intermediate states. A quota records application
units in the abstract machine. Hardware backends, device I/O and task slots stay
in the original project.

## Earlier programs

The project was called V until December 2026. The tag `pre-lorenz` marks the
last revision under that name. The former `greenfield/` examples now live in
`examples/` with the `.lor` extension. The [first pilot](../trials/01-observatory/REPORT.md) keeps its original
filenames and hashes.

The Git tag `pre-greenfield` (revision `704ef7f`) preserves the original
language, documentation, experiments and fifteen trials. Of its 75
`examples/library/*.vlib` files, 17 check unchanged. The
[compatibility probe](../tests/loan_compat.py) examines the 44 that define
a mutable array function. All 75 **isolated fixed-length functions**
check with their original annotations. The other 31 functions resize,
stream or commit. Port these with [owning procedures](Pool.md)
and [streams](Stream.md). This measures source compatibility.
For data comparisons see the tests below.

## Reproduce the checks

```sh
lake build
lake test
lake env lean tests/Audit.lean
```

These commands are self-contained. The axiom audit includes private
declarations and the CLI and allows only `propext`, `Classical.choice`
and `Quot.sound`. The suite runs all example programs and independent
Python oracles for heap operations, median maintenance, spanning forests,
thresholds, quota transfers, assembly and provider changes. [The law suite](../tests/laws.py)
checks relationships between answers from the CLI. Run
`python3 -B tests/laws.py --list` for the catalogue.

Replay both frozen author trials with the current checker. The second
[trial](../trials/02-handoff/REPORT.md) uses a generated public interface,
a resumable owner and a storage refusal. The author calculated the
portable estimate exactly before rounding the submitted budget.

```sh
(cd trials/01-observatory && python3 -B score/replay.py ../../.lake/build/bin/lorenz)
(cd trials/02-handoff && python3 -B score/replay.py ../../.lake/build/bin/lorenz)
```

For an optional historical comparison, run `bash tests/compare_legacy.sh`
after building Lorenz. It uses the pinned revision in local Git history,
builds a temporary copy and compares codec, booking, log, ingest and
array programs against the old interpreter and Python models. Pass
`--legacy DIR` to reuse a built copy of that revision.
