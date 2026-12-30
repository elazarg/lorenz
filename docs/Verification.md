# What a Lorenz result proves

Lean checks claims about the **typed program returned by elaboration**.
Some checks also fix the source texts, the bytes of a compiled module
or the resources available for a particular launch. The command line
runs the checks and formats their answers. Names below omit the Lean
namespace prefix `Lorenz`.

Start with a [source claim](#review-one-claim), a [compile-time
value](#compile-time-values), a [WebAssembly module](#compiled-webassembly)
or a [GPU map](#gpu-maps). The [proof boundaries](#proof-boundaries)
apply throughout.

## Review one claim

From the repository root after `lake build`, compare one execution with a
claim about every pool of at least 13 cells.

```sh
lorenz=.lake/build/bin/lorenz
"$lorenz" trace examples/telemetry.lor 71 13 2
"$lorenz" check examples/telemetry.lor
lake env lean tests/Audit.lean
```

1. Read the [pool](../examples/telemetry.lor) and its [provider](../examples/lib/record.lorlib).
   Check the three drops in order. The last array `[4,0]` records the
   first logged sample and the number of misses. The trace spends 71
   steps at 13 cells. The static estimate allows 94 steps and 30 cells.
   The header proof establishes that 71 steps suffice from 13 cells up.
2. Read [`Demand.seq`](../Lorenz/Resource.lean), [`Prog.run`](../Lorenz/Core.lean)
   and [`Prog.admit_iff`](../Lorenz/Admission.lean). Given valid primitive
   charges, every gate admits exactly when the receipt for that cell
   count fits the budget. A charged reservation refusal is an ordinary
   result of an admitted run.
3. Follow `namedCommand` and `checkGoal` in [Main.lean](../Main.lean) to
   [`Evaluate.verify`](../Lorenz/Scan.lean). Its successful return carries
   evidence that the reference sweep succeeded. [`Store.interval`](../Lorenz/Stable.lean)
   explains why the sweep may skip cell counts between allocation changes.
4. Read [`Parsed.header_sound`](../Lorenz/SourceClaims.lean) for the conclusion.
   The [axiom audit](../tests/Audit.lean) checks declarations imported
   from `Lorenz`, `Proofs` and `Main` against `propext`, `Classical.choice` and
   `Quot.sound`. It does not check that a file expresses its author's intent.

## Source certificates in Lean

[Source.Client](../Lorenz/Proof/Client.lean) starts with an ordered list of
source strings and logical import names. `Client.program` connects the
lexer, imports, resolved root and pool parser to `compileGraph`.
`Source.checkPool_sound` checks an independently supplied header and
grant ceilings. Its conclusion includes portable admission, spending and
an optional data observation under all conforming procedures, plus the
full goal for the original implementations.
`Source.checkMinimum_sound` checks a prediction for
the least storage threshold or impossibility. Success requires a complete
profile. See the [receipts proof](../Proofs/Receipts.lean) and the
[embedding guide](Lean.md#check-a-complete-client).

The chosen texts are part of the proposition. Which files the OS loads,
the CLI's formatting and a source author's intentions are outside it.

## Compile-time values

[`lorenz comptime FILE`](Comptime.md) reports declarations in the requested
file. It evaluates closed word expressions using earlier linked helpers.
Use `lorenz check` to verify a pool header separately.

| Evidence in [Comptime.lean](../Lorenz/Comptime.lean) | Conclusion |
| --- | --- |
| `Comptime.Stage.exactRun`, `Stage.assertion` | The recorded value and step debit are the same in every runtime environment. A successful assertion has a nonzero value. |
| `Stage.literal`, `File.expand_reference` | The literal gives the same value. Expanding a newly declared `@name` produces one token that reads back as that word, count or amount. |
| `File.exactWork`, `File.paid` | Actual expression debits across all declarations and assertions in one file sum to at most 65,536 steps. Each imported file has its own allowance. |

The meter covers expression evaluation. Parsing and other compiler work
have separate [limits](../experiments/compiler/LIMITS.md). Rebinding a
helper triggers fresh evaluation. A replacement can meet its
published price while changing a generated literal. If the expanded pool
tokens change, `lorenz relink` rejects the replacement.

## Prices for the arguments in use

[`LocalPrice.sound`](../Lorenz/Block.lean) relates the input size and
symbolic owner observations to both a direct and an amortized charge.
[`LocalPrice.cut`](../Lorenz/LocalPrice.lean) uses proved lengths and
pending widths to lower the size bound. [`readerLimit_ok`](../Lorenz/Borrow.lean)
covers each reader, including duplicates. When converting the amortized
charge into a direct one, [`Account.bounded`](../Lorenz/Store.lean)
bounds unused potential by logical size. Custom accounts must supply
that inequality.

`PriceMode.linked` fixes the original provider. `PriceMode.portable` uses
only a procedure's public facts, growth and bill. In both cases a
[closed estimate](../Lorenz/Check.lean) can keep the smaller proved
bound for each resource. The [regressions](../tests/quote_review.py)
vary sibling sizes, reader aliases, previous reservations, repeated
growth and the choice of private body.

## When a storage estimate closes the profile

Every finite core program at a fixed input has a sufficiently large
pool with no allocator refusals. [`Store.exists_clear`](../Lorenz/Stable.lean)
first finds enough space for a prefix. Extra space then keeps the prefix
stable and pays for the continuation at the same input. As a result,
[`Profile.table_complete`](../Lorenz/Bounded.lean) proves a finite reference
table exists even for a core program without a price.

[`Store.boundedPeak_iff`](../Lorenz/Bounded.lean) characterizes a uniform
ceiling `s` on the storage peak for every pool of size at least `s`.
The run at `s` must fit its storage and have no allocation refusals.
Otherwise more space would let the first refused reservation succeed,
exceeding the proposed ceiling. Conversely the absence of refusals fixes
the path for every larger size.

[`Block.portableClear`](../Lorenz/Bounded.lean) applies this equivalence to
each conforming provider at the portable quote. Each provider can still
choose a different path. From size `start` the reference profile needs
at most `quote.cells.peak − start` jumps, with subtraction truncated
at zero. `Block.uniformProfileBound` proves this even for paths where
some allocation is unpaid. Executable search retains its own work limits.

## Compiled WebAssembly

The [closed byte proofs](CompilerProof.md) replay the unrestricted
and header-restricted policies against literal source graphs and
binaries. The second also checks the caller's receipt limit.

[`lorenz target`, `lorenz compile` and `lorenz certify`](Compiler.md) distinguish the
source budget from the resources needed to run a binary. The first two
search for a fitting implementation. The third checks supplied bytes
directly. An [LLVM proposal](LLVM.md) faces the same checks as a built-in
candidate.

[`Wasm.Certificate.run`](../Lorenz/Wasm/Certificate.lean) proves successful
metered execution on every input under any target budget covering the
validated bill. The [decoder](../Lorenz/Wasm/Decode.lean) and
[analysis](../Lorenz/Wasm/Analyze.lean) cover a single function in a restricted
subset. The bill counts executed instructions including the return,
peak operand stack and control depths, locals including parameters,
fixed memory pages and complete module bytes.
[`Wasm.Solution.run`](../Lorenz/Wasm/Search.lean) applies this to the selected
module under the requested limits. Search gives no optimality guarantee.

| Source | What the certificate adds |
| --- | --- |
| Closed pool | [`Wasm.Pool.refines` and `delivers_iff`](../Lorenz/Wasm/Validate.lean) cover all unsigned 32-bit triples of steps, cells and frames. Denial is a successful return of zero. On admission the receipt gives the exact peaks, net debits, released arrays, publication tags, capacities, reservation outcomes, shortfalls and ordered quota movements. |
| `--from-header` | [`HeaderDeployment.returns_zero`, `exact_run` and `witness`](../Lorenz/Wasm/Source.lean) prove denial below the declared cell minimum, exact behavior for every representable triple above or at that floor, and delivery at the declared triple. [`Table.allDenied_run_iff`](../Lorenz/Wasm/Validate.lean) characterizes the unrestricted warning. |
| `--receipt-bytes N` | [`Pool.receipt_bound` and `receipt_bound_from`](../Lorenz/Wasm/Validate.lean) bound the read at the actual returned pointer under either storage policy. [`lookupMeasured_span` and `lookupMeasured_denied`](../Lorenz/Wasm/ReceiptBudget.lean) identify the header plus the parser's consumed span on admission and zero bytes on denial. [`Deployment.reads` and `HeaderDeployment.reads`](../Lorenz/Wasm/Source.lean) apply the caller's cap to the selected module. Host allocation, rendering and elapsed time remain outside the proof. |
| Named pool | [`Wasm.Pool.deploy`](../Lorenz/Wasm/Source.lean) checks any declared header and optional `--allow` caps. `Verified.settles` accounts for payment and refund. `Verified.authorized` covers every prefix of the quota trace when caps are supplied. `Verified.relink` requires unchanged pool tokens and a freshly validated replacement. The bills and traces can differ while both modules meet the same header. |
| [Open plugin](Plugins.md) | [`Plugin.Certificate.deployed`](../Lorenz/Plugin/Deployment.lean) proves the outcome and attempted payload for every representable input, grant and host reply with matching argument count. When admitted, the host stages each input at its own fixed offset. The same execution succeeds with a trap on reads outside the initialized prefixes or stores beyond the scratch peak, including discarded writes. [`Certificate.deployed_meter`](../Lorenz/Plugin/MemoryMeter.lean) proves the actual path in linear memory has the operation count, operand peak and label depth reported by `trace`, all within the target bill. The trusted boundary includes the correspondence of the checked instruction grammar to the Wasm engine and the host callback's behavior. |
| [Typed replies](PluginLookup.md) | [`Lookup.deployed` and `request`](../Lorenz/Plugin/Lookup/Deployed.lean) cover ordered queries, publishing, credit charges and request ceilings. [`Allowance.publication_iff`](../Proofs/AllowancePolicy.lean) gives the exact payee order and balances for the compiled example, assuming a synchronous host snapshot. |
| [Fallback delivery](PluginDelivery.md) | [`Delivery.finish`](../Lorenz/Plugin/Delivery/Protocol.lean) charges each attempted import in order and stops on acceptance, exhaustion or abort. [`Single.deployed`](../Lorenz/Plugin/Delivery/Single.lean) and [`pipeline_deployed`](../Lorenz/Plugin/Delivery/Pipeline.lean) include the attempt record and guest bill. [`Change.receipt_eq`](../Lorenz/Plugin/Delivery/Relink.lean) preserves the complete receipt under strict replacement. |
| [Byte readers](PluginFiles.md#decode-bytes-into-full-words) | [Address laws](../Lorenz/Plugin/Mixed/Address.lean) cover the reader region, alignment padding and full-word stores. [`Mixed.physical`](../Lorenz/Plugin/Mixed/Deployment.lean) relates the report to the actual little-endian bytes. The [compiled codec](../Proofs/VarintRoundTrip.lean) includes host staging between two independently checked modules. |
| [Packed plugin](PluginFiles.md#pack-input-and-output-bytes) | [`Packed.deployed`](../Lorenz/Plugin/Packed/Deployment.lean) covers the outcome, attempted payload and meter. [`Packed.index_eq`](../Lorenz/Plugin/Packed/Address.lean) relates byte addresses to logical cells. [`Write.body`](../Lorenz/Plugin/Packed/Write.lean) and [`Expr.fitsValue_ok`](../Lorenz/Wasm/ValueBound.lean) justify narrowing writes. [`Paths.checked`](../Proofs/PathsBytes.lean) ties a specific one-page module to the [record filter](../Proofs/Paths.lean). |
| [Owning procedure](Owners.md) | [`Artifact.deployed`](../Lorenz/Owner/Deployment.lean) relates a certified `--owner` build to the original typed call on a fresh or [returned](Owners.md#reuse-a-returned-array) array with the given spare within its bound, including grant denial, exact owner and usage on an offer, host status and both guest meters. Append translations admit arbitrary initial memory. Full replacements require staged words on admission. [Two-owner appends](OwnerAppend.md) stage the source and assume accurate destination length and spare metadata. [`carry_all`](../Lorenz/Owner/Carry.lean) counts the live cells of the entire result at the next call. [`Scan.block_exec`](../Lorenz/Owner/Visit.lean) proves exact work and writeback, including the counter bound. [`Script.improve_admitted`](../Lorenz/Owner/Optimize.lean) preserves funded transports when sharing expressions. |
| [Owner continuation](Owners.md#reuse-a-returned-array) | [`carry`, `carry_with` and `compose_fits`](../Lorenz/Owner/Carry.lean) identify continuation on an accepted owner with typed sequencing under a shared procedure grant. The proof uses the live footprint. Transport, host decisions and credits are separate for each call. |
| [Batch worker](../experiments/review/batch/README.md) | [`Batch.sent_iff`](../Proofs/Batch.lean) composes three byte-checked modules using a modeled host. [Source quotes](../Proofs/BatchBudget.lean), [guest meters](../Proofs/BatchMeter.lean) and the [length forecast](../Proofs/BatchForecast.lean) account for admitted, denied and skipped calls. [A policy contract](../Proofs/AllowanceContract.lean) preserves [receipts](../Proofs/BatchPolicy.lean) across three implementations when their admission decisions agree. [The request budget](../Proofs/BatchAccount.lean) covers each path and gives a delivery condition for funded runs. [A compiled word function](../Proofs/BatchQuote.lean) computes that account from the message and audit lengths. [The planner](../Proofs/BatchChoices.lean) minimizes the operation ceiling among the three eligible policies or proves none fits. The JavaScript implementation, image checksum checks, copying and the cost of external callbacks are outside the proof. |
| [Changing inputs](OwnerAppend.md#keep-the-destination-and-change-the-source) | [`Handoff.usage_eq` and `sequential`](../Lorenz/Owner/Handoff.lean) account for releases, fresh staging and the peak at either endpoint. The host must supply every resident owner with its true capacity once. |
| [Allocating stream](Owners.md#retry-a-frame-reservation) | [`Plan.produce_eq`](../Lorenz/Owner/Produce.lean) accounts for planning, reservation and the prepaid write. [`Paths.retry_ok`](../Lorenz/Owner/Retry.lean) proves a measured pass can serve all equivalent attempts, including a [retaining footer](../Lorenz/Owner/Rollback.lean) that reuses the host’s original data. [`checkpointWidth`](../Lorenz/Stream/Measured/Checkpoint.lean) bounds scratch on both paths. [`changes_admitted`](../Lorenz/Owner/Change.lean) preserves transport grants when moving charges out of loops. |
| [Unlisted payment supplier](../experiments/review/batch/README.md#install-a-supplier-outside-the-fixed-list) | [`Records.installs`](../Proofs/AllowanceInstall.lean) transfers the reference policy's prices and receipt law to any strict fitted replacement of the specified client with a certified binary. The replacement has its own target bill. [`Installed.submitted`](../Proofs/BatchInstall.lean) bounds the combined guest work and credits and relates funded delivery to the payment and sink conditions. [`predict_deployed`](../Lorenz/Plugin/Lookup/Prediction.lean) predicts a certified lookup's receipts from a single refusal trace and quote on one input with fixed successful lookup values. |
| [Plugin budget fitting](Fit.md) | [`Fit.State.source` and `Fit.Proofs.covered`](../Lorenz/Plugin/Fit.lean) tie the installation to the checked supplier and bound its unchanged pass. [`Lookup.relink_quote`](../Lorenz/Plugin/Lookup/Relink.lean) verifies portable steps, cells, frames and calls for every input shape and argument. `--same` additionally requires behavioral agreement. |
| [Owning provider swaps](Owners.md#replace-an-imported-stream) | [`Relink.admission`](../Lorenz/Owner/Relink.lean) preserves every funded transport grant. With `--same`, `Relink.identical` preserves each execution for the same host and quota. `Relink.request_eq` equates the decoded calls, including logical denials and receipts, within the input bound. |
| [Hand-written frame](../experiments/review/owners/README.md) | [`FrameLowering.correct`](../Proofs/FrameLowering.lean) relates one compiled stream to a staged owner call. Given a funded transport and credit, the attempted report recovers the exact source result and charges, even on host refusal. [`FrameDelivery.complete`](../Proofs/FrameDelivery.lean) characterizes all grants guaranteeing a left return across a length bound. |
| [`--word FN --sweep PARAM COUNT`](Compiler.md#budget-several-calls-to-one-word-function) | [`Sweep.checked`](../Lorenz/Wasm/Sweep.lean) covers the whole sequence using one operation balance, including each refund. `least_ops` and `refused_iff` cover the checked candidate list. [A complete price query](../Proofs/BatchQuoteSweep.lean) returns the proved account for any certified implementation. The shipped quote needs at most 576 guest operations. |
| Open `--word FN` | [`Wasm.Kernel.paid`](../Lorenz/Wasm/WordCheck.lean) connects a call funded at the source price to the same result in the module for arbitrary arguments. `feedback` can tighten the published upper bound using the decoded result range. A cheaper target leaves the source price unchanged. |

An [experimental checker](../Lorenz/Wasm/Ceiling/Certificate.lean)
also takes ordinary integer Wasm modules without a source plan.
`Ceiling.Certified.prefix` bounds every finite execution prefix of
`run` with a given maximum first argument. The remaining arguments
are arbitrary. The [model](../Lorenz/Wasm/Ceiling/Semantics.lean)
allows arbitrary loads, global reads and callback replies and charges
an instruction even if it traps. [The proof rule](../Lorenz/Wasm/Ceiling/Check.lean)
checks the budget left at each proposed control point. A
[nonterminating guest](../Proofs/CeilingReader.lean) has no finite
certificate, even at length zero. This needs ordinary Wasm validation
and assumes agreement of the [decoder](../Lorenz/Wasm/Ceiling/Decode.lean)
and instruction model with the engine. It proves no memory discipline,
useful result or bound on host work or re-entry.

[Three literal examples](../Proofs/CeilingExamples.lean) from clang
are checked by the regular Lean build. The [standalone experiment](../experiments/compiler/ceilings/README.md)
can also search for a proof using Z3. Lean checks every transfer even
when the proposal comes from a saved file. [Three hand-written schedules](../Proofs/CeilingPrices.lean)
price the same bytes by the original unsigned length, including a
quadratic price for payment 7. [Settlement](../Lorenz/Wasm/Ceiling/Settlement.lean)
establishes the refund with a matching meter and relates it to the
continuation's demand. [The comparison](../experiments/compiler/ceilings/Prices.md)
measures reserved instructions. The earlier [experimental tables](../experiments/review/ceilings/RESULTS.md)
remain separate test evidence.

For a direct plugin with publication imports, [the reader](../Lorenz/Plugin/Read.lean)
also checks a [second decoding](../Lorenz/Wasm/PrefixDecode.lean)
of the admission instructions. The decoder resolves the exported function
in the submitted bytes and reads both arms of every conditional. Its
[instruction interpreter](../Lorenz/Wasm/Prefix.lean) has no memory or
call instructions. [`GateCode.admission`](../Lorenz/Plugin/Prefix.lean)
proves that every denied request of the correct arity returns zero within
this prefix. An admitted request reaches the body with the predicted locals
and an empty stack. For a single publication port, `GateCode.dispatch`
continues with the structured memory and publication model.

For every certified direct word guest with the default `lorenz.publish`
port, the checker also compares the entire function instruction by
instruction. [Scoping](../Lorenz/Plugin/DirectSupported.lean) keeps
the private loop cursors separate from the reader lengths, even when
a zipped traversal starts inside another loop. [`DirectPlan.execute`](../Lorenz/Plugin/DirectDispatch.lean)
composes [gate](../Lorenz/Plugin/GateCode.lean),
[body](../Lorenz/Plugin/DirectBody.lean) and
[settlement](../Lorenz/Plugin/DirectFinish.lean) with the instruction
semantics. [`Receive.both`](../Proofs/ReceiveInstructions.lean) runs
the two literal decoder modules with their respective ceilings.
Each returns the same source outcome under the same grants and host.
The [trace comparison](../tests/plugins.py) checks status and payload
against Node and all three costs against the WABT-based meter.
It also covers [nested traversals](../tests/plugin_traversal.py) and
[guarded reads and writes](../tests/plugin_update.py).

[`Booking.identical`](../Proofs/BookingGate.lean) checks both warehouse
binaries for every combination of their seven i32 arguments. A denial
takes 22 instructions for excessive lengths, 46 for short steps, 58 for
short cells and 61 for missing frames. An admitted request spends 59
instructions before the body. These counts exclude delimiters and host work.

For pipelines, the [wrapper decoder](../Lorenz/Wasm/PrefixWrapper.lean)
checks the publication and optional lookup signatures, the exported
function index, the scratch global and the boundaries of all private
bodies. [`Pipeline.Certificate.admission`](../Lorenz/Plugin/Pipeline/Admission.lean)
also covers shared price calculations. [`resume_lookup`](../Lorenz/Plugin/Pipeline/Resume.lean)
connects the resulting locals and charge to the structured memory model.

In the [record-oriented payment guest](../Proofs/AllowanceRowsGate.lean),
the admission prefix costs 67 instructions on accepted inputs shorter
than 512 words. At 512 words a shorter branch reduces this to 65. A
longer input returns zero after six. [Three further checks](../Proofs/AllowanceRowsQueries.lean)
use the actual instructions at the lookup sites. A valid producer must
hand over at most 256 complete three-word records. At each record, zero
call credit causes a return before loading the key. A missing reply
causes a return before the store. The helper bodies, loop transfers,
memory effects and host calls still use the structured semantics.

For a plugin, [`Plugin.replay`](../Lorenz/Plugin/Replay.lean) checks the
source graph and the submitted bytes under a supplied target bill.
[`Receive.swap`](../Proofs/Receive.lean) proves identical outcomes for
two concrete binaries, including denied and malformed requests. Both
plugin and pool proofs use `Named.Source.Program` to relate the parsed
entry to every supplied text. [`Prepared.meter_slots`](../Lorenz/Plugin/Locals.lean)
bounds the number of distinct bindings retained by the trace interpreter.
Repeated writes cannot grow the map beyond the writable slots, even in
a nested scan. This bound excludes the host representation overhead.

[`Code.optimize_correct`](../Lorenz/Plugin/Optimize.lean) preserves
evaluation on arbitrary reader lists and initial states, including
partial expression evaluation and early exits. `Code.predicate_correct`
proves that an eager selection can replace a branch with matching writes
when the newly evaluated expressions cannot trap. The [word checker](../Lorenz/Wasm/Analyze.lean)
provides this evidence and recovers singleton results over arbitrary
32-bit inputs. A [prepared plan](../Lorenz/Plugin/Prepare.lean)
carries that equality to the lowering proof. Each plan rechecks local
access, layout and gates. The [selector](../Lorenz/Plugin/Search.lean)
checks the emitted bytes, ranks the resulting bills, and returns proofs
of both the deployment and request limits. The ranking procedure is
outside the safety argument. `Selection.covers` bounds every trace at
the specified lengths. Successful certification of supplied bytes
requires a full match against one of the plans.

For an indexed read the [memory simulation](../Lorenz/Plugin/Memory.lean)
relates an unsigned bounds check and the conditional load to a single
source lookup. A miss cannot read the table. The two paths keep the
same enclosing scan cursors. [`Stream.Index`](../Lorenz/Stream/Index.lean)
equates lazy, array-backed lookups with the specification's list indexing
for the source evaluator, the fuel check and the trace interpreter.
[`Gather.verified.gather`](../Proofs/Gather.lean) specializes the memory
and meter proof to the [289 submitted bytes](../Proofs/GatherBytes.lean).
`sent_iff` and `lookup` specify authorization and request order, including
repetitions. `verified.scratch` shows exactly which words may change even
when a miss prevents publication.

[Frequency queries](../experiments/review/FREQUENCIES.md) have two
implementations with different grants. [`Frequencies.same`](../Proofs/FrequenciesBytes.lean)
proves that both checked modules give the same host outcome exactly when
their funding decisions agree, for the same inputs, credits and host
reply function. Their initial scratch may differ. `published` proves
that an attempted batch contains the natural counts in request order.
[`indexed_usage` and `scan_usage`](../Proofs/FrequenciesUsage.lean)
give the exact source charges on admitted paths. The host's
`selectCertified` chooses by certified ceilings. Its JavaScript ranking
and the time spent choosing are outside these theorems.

[`Plan.tally_le_boundAt`](../Lorenz/Plugin/Certificate.lean) refines the
deployment ceiling for each vector of reader lengths. It charges each
scan for the length of its own reader, including short paths that exit
via `break`. [`Memory.invokeMeter_boundAt`](../Lorenz/Plugin/MemoryMeter.lean)
carries the bound to the checked bytes for access policies that permit
the required reads and writes, given the same staging and arity conditions. `--lengths` exposes this bound.
The host must check which request and bytes it covers.

For independent inputs, [`Block.rates_ok`](../Lorenz/Stream/ByReader.lean)
bounds a pass at every vector of lengths. [`Entry.pass_priced`](../Lorenz/Plugin/Entry.lean)
relates that charge to actual work and peak scratch. The proof of
[`workPrice_sound`](../Lorenz/Plugin/Gate.lean) uses the same polynomial
at the gate, with lengths read from the Wasm arguments. The uniform
bound still sizes the module. [`streamFitsAt_sound`](../Lorenz/Replace.lean)
checks both bills across replacements. [`Entry.covers_sound`](../Lorenz/Plugin/Source.lean)
then preserves admission, including for empty readers.

At any stage, [`ByWord.pass`](../Lorenz/Stream/BySize.lean) checks a
second scratch bound using one local scalar argument.
[`Entry.local_priced`](../Lorenz/Plugin/Entry.lean) intersects that
bound with the usual width, including discarded writes.
`Entry.handoff_priced` projects it to the producer's arguments before
advancing to the next stage. [`Alarms.execute`](../Proofs/Alarms.lean)
connects the final-stage gate and packet size to the submitted bytes,
including attempted publications and writes on invalid paths.
[`Pipeline.admitted_universal`](../Lorenz/Plugin/Pipeline/Mono.lean)
proves that a length-only grant suffices for all argument values.
[`Prepared.priced`](../Lorenz/Plugin/Pipeline/Gate.lean) identifies
the expressions the wrapper actually evaluates before loading memory.
The [guest bound](../Lorenz/Plugin/Pipeline/Bound.lean) supports
either all words or the exact vector in the request. A host must
match any quoted words before it can rely on the tighter bound.

For explicit stream widths, [`Block.validWidthShape`](../Lorenz/Stream/ExitWidth.lean)
charges at most one visit's growth if every continuing visit preserves
the scratch peak. It keeps the original work schedule. The proof covers
the high water mark before any checkpoint is restored. A
[`RateQuote`](../Lorenz/Stream/Model.lean) for width protects this peak for
all readers and initial states. `RateQuote.weaken` lets clients reserve
a larger amount independently of which proof the provider used.

To fix a pool source and a module independently, combine `checkPool` and
`checkWasm` in [`Named.Source.checkWasm_sound`](../Lorenz/Wasm/Source.lean).
Both checks select the same client and typed program. The
[refund proof](CompilerProof.md) fixes two source texts and 153 bytes,
then derives one unit spent and four returned at every covered storage
size. For arbitrary conforming provider substitutions,
`Named.Source.Guarantees.compiled` transfers the portable observation
after validation against the new environment.

The compiler can also help [check a source bound](../Lorenz/Scalar.lean).
[`Wasm.Kernel.proveBound`](../Lorenz/Wasm/WordEmit.lean) tries to establish
`ensures result <= N` before publishing the proposed clause. Calls use
the published formulas available to the client. This keeps a hidden
callee body out of the proof even when a separate linked `--word` build
can unfold it. For [`lane`](../examples/compiler/fields.lorlib), run
`lorenz price examples/compiler/fields.lorlib lane 0` to see the original bound
and the size of the module that proves the tighter bound of 15.

With `--suggest`, [`Wasm.Kernel.Suggestion`](../Lorenz/Wasm/Suggest.lean)
relates the parsed source formula to all returns of the original helper.
Its `bounded` theorem justifies the recovered ceiling. Exact claims,
including those proposed by a compiler, are
[checked separately](../Lorenz/ScalarExact.lean) before any use of their
ranges or reuse in code generation.

## GPU maps

The [GPU commands](Gpu.md) have three distinct conclusions.

| Check | Evidence and scope |
| --- | --- |
| `lorenz check` or `lorenz gpu FILE FN` | [`Gpu.Job`](../Lorenz/Gpu/Contract.lean) checks that the rounded grid fits the 32-bit index space and that logical reads, writes and the sum of helper prices fit the requested caps. Device limits remain pending. |
| `--inspect IMAGE` | [`Gpu.Inspection.linked`](../Lorenz/Gpu/Check.lean) ties the metadata, descriptor and code to the [submitted image](../Lorenz/Gpu/ElfProof.lean). Inspection checks arity, workgroup size, reported resources and any allocation requirement. A different computation can pass these checks. |
| `--certify IMAGE` | [`Gpu.Native.Certificate`](../Lorenz/Gpu/Validate.lean) adds instruction decoding and checks the register footprint, indexing, tail guard and word computation. `step` gives the linked helper's result for each active lane and no access for an idle lane. `address_ok` proves aligned, in-bounds addressing for valid regions. `full_trace` gives the exact logical byte totals in any permutation of the grid. |

[`Gpu.Native.Certificate.end_to_end`](../Lorenz/Gpu/Certified.lean)
connects the submitted bytes to a complete trace. Each output slot
occurs once, and actual source charges fit the declared budget.
[`GpuProof.concrete`](../tests/GpuImage.lean) specializes this to the
[checked source](../tests/GpuProof.lean) and a complete file from the
offline [GPU solver](Gpu.md#what-the-checks-establish).

With a caller-supplied `--profile`,
[`Gpu.Shape.feasible_iff`](../Lorenz/Gpu/Model.lean) characterizes how many
whole groups fit after allocation rounding. `Inspection.required`
establishes the requested minimum, defaulting to one group. An explicit
`resident_groups` requirement needs a profile when inspecting or
certifying the image. The [GPU search tool](../tools/gpu.py) proposes
images and can rank the ones that pass these checks.

## Pool commands

For named pools, [`Named.Parsed`](../Lorenz/SourceClaims.lean) records successful
header parsing and compilation of the root's pool tokens. `Parsed.compiled`
also assumes successful graph elaboration and `parsePool`. All the
`Parsed` results below refer to that fixed block. Structural files use
[`Source.check_sound`](../Lorenz/Source.lean) and
[`Verify.source_sound`](../Lorenz/Verify.lean) after `Source.check` succeeds.
Both frontends use the same typed block and receipt checks.

| Command | Evidence required and conclusion |
| --- | --- |
| `check` estimate | [`Block.quote_sound`](../Lorenz/Check.lean) bounds usage at every cell count. `Parsed.check_sound` needs `block.check b = true` and gives admission at that budget. A larger estimate can leave a cheaper run possible. |
| `check` with a header | `Parsed.header_sound` needs the parsed claim and a successful sweep for its goal. It proves admission and the requested observation at every size from the declared minimum. [`Claim.sound`](../Lorenz/Claims.lean) adds cell, frame and step settlement. The estimate and header are separate checks. |
| `run`, `trace` | [`Evaluate.runBudget`](../Lorenz/Scan.lean) returns a funded receipt. `Funded.admitted` proves agreement with the reference admission. The underlying receipt supplies the exact result, charge and event history. |
| `funding` | With the same receipt, `Parsed.funding_iff` characterizes admission by all three peaks. At fixed adequate storage and depth, the step peak is the minimum draw. `Parsed.funding_quotas` identifies each quota peak and net. |
| `verify` | A successful sweep gives `Parsed.verify_sound` at every size from the start. [`Verify.Holds`](../Lorenz/Verify.lean) requires admission plus any requested observation, which can be a prefix of the first drop, the exact list or a suffix of whole dropped arrays, or the exact list of published arrays, plus selected spending bounds. |
| `explore` | A completed [`Evaluate.table`](../Lorenz/Scan.lean) gives the reference table. [`Profile.complete` and `exact_row`](../Lorenz/Profile.lean) cover every larger size. `Parsed.explore_iff` characterizes uniform funding, including inadequate storage. |
| `require` | A table starting at zero gives `Parsed.require_iff` via [`Profile.least_storage`](../Lorenz/Require.lean). It identifies the least sufficient threshold or proves none exists for the goal. |
| `compare` | Both tables must complete from the same start. The CLI also checks storage on both sides. No conflicts gives identical ordered drop data and per-name spending by `Parsed.compare_delivery`. [`Profile.changed_delivery`](../Lorenz/Profile.lean) gives a witness for a conflicting pair. Each program needs its own funding. |
| `portable` | [`Block.portable_bound`](../Lorenz/Check.lean) and [`Parsed.portable_sound`](../Lorenz/Portable.lean) bound the same compiled client under every typed procedure environment. A passing portable budget buys admission at that size and above. Optional `--spends` checks spending bounds from public clauses. Add `--published`, `--drops` or `--suffix` to [require data](#portable-releases) too. `--header` requires the complete declared promise. |

### What a refusal establishes

A failed reservation is an ordinary result with its own charge. Running
out of budget at a gate instead prevents the program from reaching the
next operation. [`Deficit.Evidence`](../Lorenz/Gates.lean) ties each
budget diagnostic to the first error from `Prog.attempt`. A word
preflight can prove that the current allowance is too small without
computing an expensive expression in full. A cell deficit in `funding`
rules out every step and frame allowance at that exact pool size.

[`Evaluate.verifyChecked`](../Lorenz/Scan.lean) also carries evidence for
the first failure in the reference sweep. Exhausting the checker's work
allowance remains inconclusive. A shortfall on a particular prefix can
disappear when the pool changes. [The gate tests](../tests/Gates.lean)
cover a run that would reach a peak of four at size one if execution
continued through unpaid gates. At size two the first reservation
succeeds, taking a different path whose peak is only two. `explore`
reports the next size with an affordable path.

## Portable releases

[`Releases.sound`](../Lorenz/Releases.lean) pairs a value description with
a stack for one projection of the history. Both `drop` and `publish`
record an array on the audit stack. Only `publish` affects the public
stack. The [authority check](../Lorenz/Interface.lean) excludes that
operation from any conforming procedure. A replaceable call can forget
the audit stack and preserve the whole public stack. Its returned values
still satisfy the public clauses. The analysis reuses
the same sequence, choice and iteration rules as other facts. A local
release after the call can establish a suffix. Forgetting arrays on an
analysis limit discards any claim of completeness.

[`Releases.sound_if`](../Lorenz/Releases.lean) also accepts evidence
that no allocation was refused. At the [portable storage quote](#when-a-storage-estimate-closes-the-profile),
this rules out the insufficient-storage arm of `reserve` and `issue`.
A request exceeding its `upto` limit can still fail. A procedure can
still make any choice its public clauses permit. The iteration proof
uses a total step on arbitrary inputs and proves agreement on every
visited step. No extra storage is supplied by the executable.

An array created in the client can have a [repeated prefix](../Lorenz/Period.lean).
The content invariant says its words equal `B` repeated some number of
times followed by `T`. A separate proof gives the length `L`. For
nonempty `B` the unique count is `(L − length(T)) / length(B)`.
An empty block leaves only `T`. `Tracks.period` validates the initial
pattern and `Sequence.pack_ok` verifies a new decomposition by expansion.
[`Progression.predict_sound`](../Lorenz/Progression.lean) checks the inductive
step for an arbitrary later visit. The candidate period alone proves
nothing about future writes. A positive length lets
[`Tracks.expose`](../Lorenz/Sequence.lean) expose one last complete block
before popping a word. [`Output.expand_ok`](../Lorenz/Output.lean) justifies
reconstruction when the length is exact and the result fits the limit.

[`Block.outputsFor_cover`](../Lorenz/Output.lean) relates those descriptions to
the selected projection in execution order for every environment and
cell count. `Block.published_eq` proves exact agreement on all public
results. `Output.proves_sound` checks one description. `Parsed.portable_output`
combines unconditional exit facts with admission and spending.
`Block.provesAtQuote_sound` allows either analysis to establish the
result. The CLI and `Source.checkPool` use `Parsed.funded_output` to
combine that result and the debit bounds at the given budget. Its conclusion is the
same `Verify.Holds` as a successful linked check, universally quantified
over providers. For `--suffix`, [`Verify.Holds.suffix`](../Lorenz/Verify.lean)
says that some earlier list followed by the requested arrays is the
whole observed list. No word may be added inside a requested array.

## Equivalence after admission

[`Prog.admittedTrace`](../Lorenz/TraceLaws.lean) observes the returned value,
exact usage and entire ordered history of an admitted run. Rejection
returns no observation. `admittedTrace_iff` connects that choice to
gate-by-gate admission. Sequencing is associative for this observation.
The individual rules for sequencing, products, branching, looping and
calling preserve equality under a surrounding program.

[`splitChoice.expansion`](../Lorenz/Quota.lean) identifies the conditional
split with a split, a match and an unpack. [`reserveChoice.expansion`](../Lorenz/Request.lean)
identifies a scoped reservation with a dynamic issue and a match. The
[choice laws](../Lorenz/Variant.lean) `Choice.prepare_trace` and `Choice.after_trace`
cover the resulting typed continuations under every provider binding.
The cheaper literal specialization of `issue` is outside the second law.
These proofs concern execution of the compiled commands. Source limits, static
estimates and diagnostics for two differently written programs may vary.

Comparing hypothetical traces at an unfunded size would invalidate
reassociation. An allocation without enough cells can leave zero cells,
then a release can make a subsequent reservation succeed. Grouping the
allocation and release together instead leaves their initial balance.
[The counterexample](../tests/Imports.lean) verifies both raw histories
and equal admission behavior at every budget.

## Named quotas

A successful [pool parse](../Lorenz/SourceClaims.lean) retains the typed body
and its grants. [`Parsed.quotas`](../Lorenz/Ledger.lean) identifies the grant
parser's result and proves that for each name, total spending plus returns
equals the declared amount. It holds for every choice of free cells and
every conforming procedure environment. `Parsed.receipt_quotas` connects
that result to the evaluator's exact log, including an upper bound on
every prefix. [`Signature.Implementation.conserves`](../Lorenz/Accounts.lean) proves the local form
for a procedure's input and output. An external typed implementation
must prove that it contains no grant or settlement operations.

Each quota event has two [gate projections](../Lorenz/QuotaDemand.lean).
[`Demand.replay_iff`](../Lorenz/Resource.lean) characterizes a successful
replay by its peak requirement and signed net cost. In the program,
[`Shape.accounts`](../Lorenz/Accounts.lean) replays the transfers from the
units in its inputs. At the pool boundary, `Enclosed.program_replay`
starts and finishes at zero. On the caller's side,
`Enclosed.caller_demand` gives a peak equal to the declared grant and a
net equal to the actual spending. [`Parsed.funding_quotas` and
`Parsed.funding_return`](../Lorenz/GrantLimit.lean) establish the values in
the quota lines of `funding` from the actual metered receipt.

[`Ledger.report_total`](../Lorenz/Spending.lean) links the observation used
by the checker to the sum of the spend events. [`Verify.Holds.spending_range`](../Lorenz/Verify.lean)
recovers the inclusive bounds for each requested name. `Holds.spends`
specializes this to equality. A grant supplies a
zero entry, including for a name with no spending. The conservation
theorem sums grants by name and needs no uniqueness assumption.

[`Grant.parse_valid`](../Lorenz/Quota.lean) gives unique names and local
keys, at most 64 grants and 32-bit amounts. [`Parsed.grant_paid`](../Lorenz/Balance.lean)
therefore equates the debit and return together to **one declaration**.
`Shape.input_bound` uses a proof-only observer of primitive inputs,
including the edits that evaluate expressions. `Parsed.input_units` and
`Parsed.balance_words` imply every quota there fits in a word, through
pairs, sums, seals and calls. For a visible binding at such an input,
`HasQuota.read` connects the word to the natural balance in the environment
and `Parsed.split_balance` proves a request for that word takes the
entire balance. The result assumes a parsed pool. Standalone procedures
still quantify over arbitrary natural inputs, and arithmetic on words
can wrap.

[`Enclosed.report_lookup`](../Lorenz/QuotaNames.lean) identifies the reported
names with the declared names. `Shape.locality` proves the key step.
A procedure receiving no owner of some name cannot produce an owner or
event for that name. This needs an owner count in addition to the balance
because an empty owner can still produce a zero-spend event.

[`Ledger.report_eq`](../Lorenz/Spending.lean) proves that comparison is
independent of declaration order and payment subdivision. Given both
completed tables, [`Parsed.compare_iff`](../Lorenz/QuotaNames.lean) proves
that there is no conflict exactly when the dropped words in order, the
set of granted names and the total spent under each name agree at every
covered storage size. The CLI additionally checks storage sufficiency.

With `--allow`, [`Grant.checkLimits`](../Lorenz/GrantLimit.lean) checks the
total grant for each name against a separate table supplied by the
runner. `Parsed.within_limits` bounds the grant and the sum of spending
and returns on every prefix. [`Parsed.authorized`](../Lorenz/QuotaNames.lean)
also requires the name of every movement to be in that table. Both
hold across procedure changes. `Parsed.allowance_iff` proves the policy
succeeds exactly when each declared name is authorized and its caller
gates replay from the supplied balance. Without this option the runner accepts
the source's choice of grants. Argument parsing and the selection of
limits by the caller remain outside these theorems.

[`Effects.quiet`](../Lorenz/Effects.lean) proves a zero debit when the name
cannot reach a payment. Primitive payments mention a single name.
Branches combine both sets of possible payments. Procedures can spend
only the units they receive. The checker traverses the argument types,
including both alternatives of a sum and the fixed representation under
each seal. A provider's current body is irrelevant to that test.

[`Enclosed.range_sound` and `Parsed.portable_range`](../Lorenz/QuotaBounds.lean)
bound the actual history and establish every requested spending
claim when `coversSpending` succeeds. `Parsed.portable_spends` gives
the single-amount case. Their premise is independent of the admission
budget. At or above the portable storage quote, `Enclosed.fundedRange_sound`
also justifies intersecting the range with a second estimate that
excludes allocator refusals. Each analysis can prove facts the other
misses. For example, the unconditional analysis can skip long runs of
uniform payments. `portable` uses the intersection. The `header spending`
line tests the header's own bounds, independently of the command's
requested `--spends` bounds. A wide interval is insufficient evidence
for a precise spend. It need not have witnesses at both endpoints.
[`Parsed.portable_goal`](../Lorenz/QuotaNames.lean) combines a portable budget
and portable spending bounds into `Verify.Holds` with no array observation
for all providers and all larger storage sizes.

[`Progression.predict_sound`](../Lorenz/Progression.lean) proves every inferred
constant-rate segment against `Prog.iter` for the exact number of visits
it covers. [`Holds.of_entails`](../Lorenz/Strength.lean) justifies using a
stronger result to establish the requested facts at the next visit.
[`Mark.inFirst_iff`](../Lorenz/Fact.lean) preserves the meaning
of the existing facts, including sequence origins, when adding fresh
variables for the changing amounts.

[`Analysis.across_sound`](../Lorenz/Flow.lean) preserves every alternative
through the next transfer, including a join of numeric intervals before
a short continuation. [`Mark.shared_ok`](../Lorenz/Strength.lean) proves that
a joined description holds for each original alternative.

[`Progression.optional_sound`](../Lorenz/OptionalStep.lean) bounds payments
when a visit can leave the amount unchanged. It also verifies a mix of
mandatory and optional charges against one common visit count. [`Change.Rate.step`](../Lorenz/Change.lean)
justifies both sides of a proposed change on an arbitrary projection.
`Change.Offset.times_succ` and `Change.Rate.iter` compose the resulting
lower and upper bounds through every visit. `Change.infer_sound` checks
the observations used to start that induction. These offsets describe
saturating bounds. Admission still requires every peak to fit.
[`Holds.tighten`](../Lorenz/Strength.lean) combines independently proved facts
about the same value.

[`Analysis.loop_sound`](../Lorenz/Iteration.lean) joins the segments, payment
bounds, ordinary iteration and invariants. The suffix proof
uses the free space left by individual visits, including on hypothetical
runs below the storage threshold. `Analysis.segmentLimit_bound` accounts
for at most two passes per proposed segment, including proposals
that are discarded or retried at a shorter length.

[Stock.atomic](../Proofs/Stock.lean) uses only the resolved public
clauses and conservation to prove all-or-nothing assembly for an arbitrary
provider. [Worker.publicOutcome](../Proofs/Worker.lean) proves the
per-send debit, exact append, progress with credit and spare capacity,
and restoration on refusal. Both use [`lorenz_clauses`](Lean.md#read-the-public-clauses)
to recover the public promises. `Worker.payment` requires an extra law
about progress on a resize. `Worker.certified` proves it for the
supplied implementation.

[Worker.exchange_agrees](../Proofs/Session.lean) composes three
public interfaces across launch, any finite series of attempts and
cancellation. Attempt `i` takes the job returned at `i−1`. A success
appends exactly its argument, even if the provider changes. The total
charge in the concatenated execution histories equals the number of
successes. `Worker.exchange_all` requires at least as many credits
and spare positions as attempts. It also guarantees all words in
order. The theorem concerns the returned owner and the individual
interpreter runs with supplied free-cell counts. Funding a particular
composition and observing **all** of its array drops are separate
obligations.

[SendPair.certified](../Proofs/SendPair.lean) uses only the public
signature of [a wrapper](../examples/quotas/pair.lorlib). The payment
equals the length of the accepted prefix. It lies between
`min(2, credit, room)` and `min(2, credit)` inclusive. This theorem
makes no assumption that a replacement delegates to the original
single-message provider.

## Libraries and replacement

[`stream_min_trace`](../Lorenz/Delivery.lean) proves that narrowing a
reservation to a proved upper bound on the output leaves the entire
trace unchanged. [`StreamPrice.block`](../Lorenz/StreamPrice.lean)
uses that equality to charge a width based on the input size.
[`Width.eval_seq`](../Lorenz/Width.lean) covers both widths when the
second operation receives the larger owner. Its refinement rule is
preserved by sequences, choices and counted loops.

[`PriceBound`](../Lorenz/Interface.lean) states the growth and amortized
charge inequalities on executions. `Growth` bounds both logical size
and capacity plus potential. A pure edit must preserve total backing
capacity. [`Shape.estimate`](../Lorenz/Block.lean) proves both growth
inequalities and the direct bound. [`PriceBound.ofShape`](../Lorenz/Pricing.lean)
recovers the structural price. In [the loop proof](../Lorenz/Storage.lean),
`Kind.storage_bounds` places the fixed portion of the storage inside
its type’s range. `PriceBound.reuse` applies
[`Shape.balanced`](../Lorenz/Conservation.lean) with the unused portion of
that range held in reserve. It bounds the peak and net change across
the entire loop, including changes of alternative.
[`PriceBound.atExit`](../Lorenz/Reclaim.lean) uses the same balance
equation at each named statement and prefix. The fixed part can grow
by at most the maximum exit layout minus the minimum entry layout.
If arrays can survive, `Growth` bounds the rest by three times the
logical growth. Tightening the net leaves the peak untouched.
[`Procedure.quote_fits`
and `Procedure.sound`](../Lorenz/Pool.lean) show that a linked estimate
fits the bill and still covers the execution.

| Command | Evidence required and conclusion |
| --- | --- |
| Library `interface`, `check`, `price` | For elaborated definitions, [`Scalar.Helper`](../Lorenz/ScalarExpr.lean) carries proofs of cost, range and any exact formula. [`Loan.Func.sound`](../Lorenz/Loan/Program.lean) bounds work at the maximum input length and [`index_safe`](../Lorenz/Loan/Safety.lean) excludes invalid accesses. [`Stream.Func.work_bounded` and `bounded`](../Lorenz/Stream/Sound.lean) bound one pass and emissions when each reader fits the size. |
| Procedure `check`, `price` | Given a bound on logical input size, [`Procedure.billed`](../Lorenz/Provider.lean) covers dispatch, work and growth. [`Procedure.sound` and `obeys_declared`](../Lorenz/Pool.lean) cover the linked estimate and resolved exit clauses respectively. |
| `next`, `if fits` | Given a resolved method and sufficient size bound, its bill covers the method. [`Next.test_run`](../Lorenz/NextTest.lean) checks the actual handle size. [`Next.dispatch_sound`](../Lorenz/Next.lean) proves admission for a typed implementation with matching arguments and a sufficient budget. See L3 below. |
| `check NEW --against OLD` | [`Compatible`](../Lorenz/SourceClaims.lean) includes nominal types, public measure paths and methods, procedure conformance and a successful library check. [`Modules.against_sound`](../Lorenz/Replace.lean) and [`Named.conforms_sound`](../Lorenz/Provider.lean) give matching exports with the checked bounds, word formulas and procedure clauses. |
| `relink` | [`relinkGraphs`](../Main.lean) returns evidence of [`Relinked`](../Lorenz/SourceClaims.lean) for the loaded graphs and chosen path. [`Rewire.edges` and `unique_paths`](../Lorenz/Modules.lean) describe the substituted sources and their unique canonical paths. The provider selected in the rebuilt registry is compatible and both registries have the same client path and pool tokens. `Parsed.relink_sound` proves both satisfy the original header, including any exact drops and spending bounds, at every covered size. A headerless client has no delivery guarantee. |

[`Bound.fits_sound` and `Quote.publish`](../Lorenz/Loan/Compare.lean) justify
the polynomial ceilings for loans and streams. [Formula.bound_eval](../Lorenz/Stream/Formula.lean)
connects the stream's work and emission formulas to those same bounds.
The [public view](../Lorenz/Public.lean) renders the selected bindings and
their signatures. For `--resources`, `Kind.resources_iff` identifies
the listed names with the ones used by the authority check.
`Named.Types.covers_resources` preserves the aggregate storage and
quota summary of each compatible owner type. Text formatting remains
outside the proof boundary.

[Amount.le_iff](../Lorenz/Amount.lean) characterizes comparison for independent
natural observations. `eval_join` proves pointwise maximum and `shift_ref`
connects successive changes to the resource algebra. The
[interval rules](../Lorenz/Interval.lean) and [storage proofs](../Lorenz/Extent.lean)
cover changes to length, width and spare.
[Partition](../Lorenz/Partition.lean) tracks remaining balances through
splits and merges. [WordFlow](../Lorenz/WordFlow.lean) proves that its bounded
simplifications preserve the value of a word expression.
[Analysis.loop_sound](../Lorenz/Iteration.lean) relates repeated analysis to
the interpreter, including loss of precision when its allowance runs out.
[Fact.check_sound](../Lorenz/Post/Split.lean) checks the provider's clauses.
[Fact.publish_sound](../Lorenz/Post.lean) justifies the caller's deductions.
[Post.possible_sound](../Lorenz/Post.lean) proves that filtering contradictory
numeric bounds retains every reachable result.
These theorems concern resolved observations. Numeric equality expands
into a lower and an upper bound. A sequence clause compares initialized
words directly. [Satisfies.append_eq](../Lorenz/Post/Path.lean) gives
the exact input prefix and ordered suffix on a reached result path.
`Satisfies.contents_eq` specializes this to preservation.
`Satisfies.concat_eq` covers multiple input sequences. [`Tracks.join`](../Lorenz/Sequence.lean)
preserves their order, including repeated paths. [`Func.copy?`](../Lorenz/Stream/Copy.lean)
proves the identity of the emitted sequence for a direct reader copy.
[Stream calls](../Lorenz/Borrow.lean) use it to refine the successful
write. [`Post.rebase_sound`](../Lorenz/Post.lean) transports the paths
through a call and substitutes the word arguments. Each term must be exact.
[Tracks.pop](../Lorenz/Sequence.lean) recovers both the predecessor and
the final word in a known nonempty suffix. `fitsWords` prevents a
larger natural from being mistaken for that 32-bit word.
[write_copies](../Lorenz/Pool.lean) relates a constant indexed write to
the ordinary ticket fill. [Post.present_sound and Post.absent_sound](../Lorenz/Post/Path.lean)
distinguish known, missing and opaque paths. An exclusion requires
the whole path to be absent. [Clause.covers_sound](../Lorenz/Post/Compare.lean)
preserves these clauses under replacement.

## Data laws for library code

The [library proofs](Lean.md) cover stack push and pop, sorted insertion,
[search](Loan.md#grouped-positions-and-binary-search), one pass of the merge stream and the [funded encoder countdown](Resumption.md#counting-funded-resumes).
Run `lake build Proofs` and
`lake env lean examples/LibraryLaws.lean` to review their claims.
[Shape.history_cells](../Lorenz/Footprint.lean) transports the cell
budget through the actual path, including framed calls and loop bodies.
For example, `Block.admitted_edit_length` bounds each buffer in an
executed edit input in a closed pool of at most 2³² cells. This excludes
the index saturation counterexample for [membership](../Proofs/Search.lean).
The theorem observes first-class buffers. It does not inspect data
captured by arbitrary Lean functions.

[Signature.certifies_iff](../Lorenz/Refinement.lean) reuses the ordinary
contract of a matching provider. [Import.substituteWith](../Lorenz/Refinement.lean)
applies the link theorem to clients that require the additional law.
[View.sound](../Lorenz/Boundary.lean) relates the program with visible calls
to the ordinary linked execution, including usage. [OpenBody.sound](../Lorenz/Proof/Open.lean)
applies the same continuation transformer at these boundaries.
[Primed.fromDrain](../Proofs/Primed.lean) composes two levels of source calls
under a single provider environment. Its assumptions identify which
bodies stay in place and which selected procedures must satisfy extra laws.
These proofs depend on the included source text and Lorenz elaboration.
They do not verify the filesystem loader or establish an independent
semantics for the source language.

## Demonstrations

Run `lorenz demo --help` for the commands below. Lean clients importing
`Lorenz` get the language without these examples. The executable imports
the demonstrations separately and includes them in the axiom audit.

`guarantee log` and `guarantee ingest` use evidence about [embedded
sources](../Lorenz/Examples.lean) at the supplied cell count. `Examples.log`
checks both sources at two frames. `Examples.reading` checks the exact
draw and drops at three frames. The [demo commands](../Lorenz/Demo.lean)
execute separate Lean programs.

| Command | Model and premises |
| --- | --- |
| `booking` | [`Booking.client_result` and `pool_result`](../Lorenz/Booking.lean) give the arrays and usage at four cells. |
| `log` | [`SampleLog.portable` and `funded`](../Lorenz/Retry.lean) require a conforming provider and at least five cells. Admission uses the stated draw and two frames. |
| `ingest`, `ingest-early` | [`Ingest.admitted_iff` and `profile_exact`](../Lorenz/Ingest.lean) characterize admission and the outcomes from seven cells for the chosen release order. |
| `codec` | [`Codec.encode_exact` and `decode_exact`](../Lorenz/Codec.lean) give data and work for the actual input length and previous word. |

## Keep embedded sources current

Lean reads `include_str` files while elaborating a module. An incremental
build can reuse that module after its external input changes unless Lake
tracks the input. [The build configuration](../lakefile.toml) lists the
embedded sources under `input_file` and assigns each group to the
modules that read them. Later library roots take precedence. An edit
to a report therefore leaves unrelated program proofs cached.

When adding a literal `include_str` to a compiled module, include its
input in the matching library's `needs`. Run `python3 -B tests/embedded.py`
(Python 3.11 or later) to check the mappings. `lake test` runs this check
too. It covers the built Lorenz and Proofs trees, including the examples
compiled into the CLI. Files passed directly to `lean` are read afresh.

## Proof boundaries

- **Source and CLI.** Filesystem resolution, lexing, name binding,
  [measure resolution](../Lorenz/Measure.lean), lowering and rendering are
  reviewed as code. There is no independent text semantics or theorem
  about printed output. A valid proof about a resolved path would
  survive a bug selecting the wrong path. [Generated parser tests](../tests/Measures.lean)
  cover products and sums up to three selectors deep around twelve terminal
  forms. The 1,020 paths include forwarded measures, quotas and exit tags.
  Six fixed declarations also have checked field equalities for every
  value of the associated type. Parsed clauses imply preservation or an
  exact two-word append for arbitrary input and output buffers.
- **Provider selection (L1).** [`Parsed.substitute`](../Lorenz/Portable.lean)
  requires `CoversCalls` for the compiled client. Each direct call
  selects the supplied implementation. [Completeness](../Lorenz/Block.lean)
  proves those bindings determine the entire linked client. The command
  `portable` proves admission even under partial rebinding. It does
  not require the user to supply a complete replacement.
- **Primitive edits (L2).** [`Edit.preflight_ok`](../Lorenz/Store.lean)
  requires an optional meter to accept exactly when the reference
  charge fits. The edit author supplies the underlying operation and
  its charge. Matching resource totals and prices alone cannot establish
  equal output data.
- **Resumption (L3).** [`Next.invoke_eq_dispatch` and `test_invoke`](../Lorenz/Next.lean)
  cover the linked procedure call on a resolved handle with packed word
  arguments. Identifying that method and staging those arguments from
  [source](../Lorenz/Pool.lean) remain elaborator responsibilities.
- **WebAssembly.** For plugins, [the reader](../Lorenz/Plugin/Read.lean)
  recognizes the bytes using a prepared plan. [`Memory.invoke`](../Lorenz/Plugin/Deployment.lean)
  executes the accepted plan with modeled instruction sequences and
  costs. Instruction proofs cover complete executions of direct word
  guests with the default publication port. Packed inputs, other ports
  and pipelines have proofs for admission and specific lookup guards. The decoder and evaluator
  share the integer readers and i32 operations
  with the rest of the checker. Their agreement with standard Wasm and
  the engine remains an assumption. Other paths still need proofs
  relating their modeled sequences to individual instructions.
  The host must use the certified bytes and ABI
  and preserve initialized memory. [Engine tests](../experiments/compiler/REPORT.md)
  provide empirical evidence about execution outside the model.
- **GPU.** Native validation covers a subset of `gfx90a` integer maps.
  The [launch model](../Lorenz/Gpu/Launch.lean) assumes the indicated grid and
  valid, aligned, disjoint buffers. Device selection, actual dispatch,
  correspondence with hardware, scheduling and cache traffic are outside
  the proof.
- **Cost model.** Steps, cells and frames measure Lorenz execution. They give
  no host time or memory guarantee. [Checker limits](Prices.md#checker-limits)
  can stop evaluation even for a funded program. An inconclusive search
  establishes no negative result.
