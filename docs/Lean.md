# Lorenz libraries in Lean

The Lorenz file contains the executable algorithm, resource bill and automatic
guarantees. A companion Lean file can state a stronger law, prove it for
an export and let clients use it through a contract. The shipped examples
leave the Lorenz grammar and the original library files unchanged.

## Read the claims

From the repository root, build the proofs and run the
[inspection file](../examples/LibraryLaws.lean).

```sh
lake build Proofs
lake env lean examples/LibraryLaws.lean
```

The report puts Lorenz's interface listing beside Lean definitions, theorem
types and axiom dependencies. It uses the sources embedded at build time.
Rebuild after editing a library. The listing is curated. Other declarations
in those libraries have no implied data guarantee.

| Export | Additional result | Premise or scope |
| --- | --- | --- |
| [stackPush and stackPop](../Proofs/Stack.lean) | A successful push followed by pop returns the pushed word and restores the original sequence. Empty pop keeps the saved word. | The laws observe `Stack.items`. The composition allows separate free space at each call. It makes no claim about restoring capacity. |
| [insort_right](Refinement.md) | Exact insertion, multiplicities, and the free space needed for success. Refusal returns the entire original buffer. | Ordering needs sorted input. Multiplicities hold on any successful call. |
| [Search](../Proofs/Search.lean) | Lower and upper ranks, inclusive interval counts, membership and exact multiplicities. All five preserve the array. | For exact answers the predicates must describe prefixes and the length must fit a word. Unsigned order suffices. [Pool admission](../Lorenz/Footprint.lean) supplies the length bound at up to 2³² cells. |
| [mergeSorted](../Proofs/Merge.lean) | The output equals Lean's `List.merge` and preserves all multiplicities. | One pass, for arbitrary readers. Two ascending readers give ascending output. The theorem does not cover reserving or extending a destination. |
| [Encoder](Resumption.md#counting-funded-resumes) | An exact count of funded resumes to internal completion. The current buffer keeps its length and capacity. | A fresh quote per turn, with arbitrary reset words. The encoded contents need a separate proof. |
| [Duet and primed](#compose-procedure-laws) | A paired yield preserves both prefixes. Completion restores any unmatched word. A caller that pushes two words gets those exact words back. | The selected reader operations must satisfy their extra laws under the same observation. |
| [assemble](../Proofs/Stock.lean) | Consume one board and two chips exactly when both are available. Otherwise return the original stock and spend zero. | The public Lorenz clauses and per-name conservation suffice for every conforming provider. |
| [send](../Proofs/Worker.lean) | A success costs one. A refusal spends zero and restores the job. Credit and a spare position force success. | The public clauses also fix the appended word. Progress on a funded resize requires the extra law for this worker. |
| [Start, send and cancel](../Proofs/Session.lean) | The recovered buffer contains the accepted messages in order after the old contents. Each costs one. Enough credit and room ensure delivery of every message. | Each call may use a different provider and free-cell count. The result concerns the returned data and the concatenated logs of those invocations. |
| [sendPair](../Proofs/SendPair.lean) | A single call appends exactly the paid prefix of `[x,y]`. | The wrapper's exported clauses suffice even when a replacement implements the operation directly. |
| [receipts](../Proofs/Receipts.lean) | The complete client spends two boards, four chips and two calls. It receives two 17s. | The budget, payments and final array are portable. The full release history and eight-cell threshold use the selected providers. |

**Replacement needs separate evidence for additional laws.** A Lorenz `--against` check preserves
the published Lorenz guarantees. A client that assumes a Lean law also needs
a proof for the first Lorenz-compatible provider the resolver selects.
[Append-only insertion](../Proofs/InsertControl.lean) passes the first
check and violates the law. The [client proof](../Proofs/InsertClient.lean)
works with any table certified for that law. Stack and merge have
proofs for the current exports. Ordinary stream replacement checks
argument and result shape, work and output bounds.

## Write a proof

Import [`Lorenz.Proof`](../Lorenz/Proof.lean) for the Lean authoring tools. Here
is the beginning of the [insertion proof](../Proofs/InsertProof.lean).

```lean
import Lorenz.Proof
open Lorenz Lorenz.Named Lorenz.Store

def source := include_str "../lib/insert.lorlib"
def insert := vproc "insort_right" from source

#check insert.api
#check insert.provider
#check insert.casesOf
#check insert.output
#lorenz_cases insert
```

Paths in `include_str` are relative to the Lean file. The example assumes
a file one directory below the root. Add each source dependency to the
proof target in [lakefile.toml](../lakefile.toml) so changes invalidate
the proof. For multiple files, supply a [source graph](#compose-procedure-laws).

1. **Choose an interface.** `vproc` infers the fields of the current
   export. Lean checks the proposed layout against the actual Lorenz procedure.
   Its bill and clauses come from the current file. To require a particular
   nominal interface, give the `Export` type explicitly as in
   [stack](../Proofs/Stack.lean). `PublicSequence` checks the public
   observation's name, path and contents. `items.owner` fixes the nominal
   kind of the input and both branches of the result. Distinct sealed
   owners can have identical Lean representations. To preserve an earlier
   price or contract, also compare against that independent interface.
2. **Write the law.** A `Signature.Law` receives the inputs, free cells at
   entry and outputs. Lay out each tuple in declaration order with a final
   `Unit`. Named patterns such as `fun (xs, value, _) free (out, _) => ...`
   make the connections visible. Keep the mathematical predicate separate
   so it can be reused for other implementations. In proofs, annotate
   binders such as `(v : Word)` when type-class inference sees only the
   encoded field kind.
3. **Inspect the cases.** `#lorenz_cases f` prints a checked equation for
   `f.casesOf` with the parameter names from Lorenz. Follow each decision to
   `post` to see the output passed to the law. This is a provider's view.
   It can show the representation of a sealed owner and private helpers.
   The public interface still comes from `f.api`.
4. **Prove the law.** Apply `f.certify`, introduce the input tuple and
   allowance, then run `lorenz_cases` to use the same equation in the goal.
   [`Buffer.reserve_cases`](../Lorenz/Cases.lean) supplies the relevant space
   inequality in each branch. [`Loan.Each.run`](../Lorenz/Loan/Each.lean)
   handles a full mutable scan once a per-visit invariant is established.
   [`Stream.Merge.run`](../Lorenz/Stream/Merge.lean) handles a two-reader scan
   emitting the selected head once the preference expression is proved.
   For a scan that always visits each word, prove one projected state
   transition with [`Stream.Fold.Implements`](../Lorenz/Stream/Fold.lean).
   Then `Stream.Fold.scanned` replaces the loop by a left fold, including
   when one visit reads another table. The [frame codecs](../Proofs/Frames.lean)
   and [indexed gather](../Proofs/Gather.lean) use the same lemma.
   For a paired scan, `Stream.Fold.ImplementsZip` and `scannedZip`
   reduce the loop to a fold over the shorter prefix. The [range
   counter](../Proofs/Ranges.lean) reads a third table on each visit.
   When a visit can break, use [`Stream.Fold.ImplementsUntil`](../Lorenz/Stream/Until.lean)
   and `scannedUntil`. They handle the loop cursor and the lifetime of
   each break. Use `open scoped Fold.Steps in` to simplify one transition.
   The [payout policy proof](../Proofs/PayoutPolicy.lean) uses these
   equations for a nested scan.
   `f.satisfies_of_eq` applies a certified law to a particular result.

### Prove a plugin against its source and bytes

1. Pick a functional model of the provider. For a large parsed block,
   [`kernel_block`](../Lorenz/Proof/Block.lean) produces a candidate
   constructor term so that each visit proof need only simplify its own
   statements. Prove a separate closed equation with `kernel_rfl`.
   [PayoutSource](../Proofs/PayoutSource.lean) does both.
   When several fields depend on the same closed computation, leave
   the equations as separate goals and call `kernel_rfls` once. The
   tactic pairs their left and right sides, checks one reflexivity
   proof in the kernel and recovers the fields by product injectivity.
   It requires closed equations. See the two [range
   deployments](../Proofs/RangesBytes.lean) and [tests](../tests/Proof.lean).
2. Use [`Plugin.replay`](../Lorenz/Plugin/Replay.lean) with a source
   graph, a literal byte array and a target bill. The kernel checks
   parsing, binary structure and costs. For large byte sequences, build the
   array from a list as in [PayoutBytes](../Proofs/PayoutBytes.lean).
   The kernel reads the list sequentially. The compiled checker uses
   [equivalent direct indexing](../Lorenz/Wasm/Decode.lean).
3. Prove the admission gate and the attempted payload independently.
   `Entry.run_publication` handles the call credit and host response.
   `Replay.staged_pair` packages the two initialized prefixes for a
   two-reader client with a uniform stride. For unequal reservations,
   check each `plan.base` as in `Ranges.Verified`. `Replay.metered` connects the source outcome to
   both ordinary and access-checked execution and bounds the charge.
   See [Payout](../Proofs/Payout.lean) for both sides of a replacement.

### Read the public clauses

Given an export `f`, the Lean term `lorenz_clauses f` proves an equation
between `f.api.clauses` and a literal list of resolved clauses. It
uses the same source object as `vproc`. Lean checks the equation by
definitional equality in the kernel. For a conforming implementation
`impl`, start with `have facts := impl.facts input free`. Then
`rw [lorenz_clauses f] at facts` exposes the promises, including guard lists
and paths through choices. [Stock.atomic](../Proofs/Stock.lean) and
[Worker.publicOutcome](../Proofs/Worker.lean) use only these promises
and conservation. The result applies to every implementation of that
signature. Use `lorenz_cases` to prove a stronger law about a specific body.

The [two-message proof](../Proofs/SendPair.lean) reads the exported
clauses of a wrapper. It identifies three outcomes, with two, one or
zero payments. The [session proof](../Proofs/Session.lean) instead
composes an arbitrary list of calls at the level of the interpreter.
Each `Attempt` supplies a provider, word and free-cell count. It passes
the returned job to the next attempt. `Worker.exchange_all` includes
start and cancellation and quantifies over every such list. The caller
supplies the budget for each invocation separately.

## Check a complete client

An embedding can specify the allowed grants and the exact header
independently of the source. This small example declares no array drops
and spends none of its credit.

```lean
import Lorenz.Proof.Client
open Lorenz Lorenz.Named Lorenz.Store

def sample : Source := .single
  "pool steps 2 cells 1 frames 0 delivers () spends (Credit = 0)
     with (quota(Credit) q = 1) {}"

def limits : Spending := [("Credit",1)]
def goal : Claim := ⟨⟨2,1,0⟩,some [],[("Credit",.exact 0)]⟩

theorem checked : ∃ x : sample.Client, Source.Guarantees x limits goal := by
  apply Source.checkPool_sound
  decide +kernel
```

The witness `x` contains a parsed program and the evidence tying it to
these texts and import names. Its guarantee records the exact header,
the caller's grant check, portable admission and spending, and full
linked delivery. To check another budget, use `Source.checkMinimum`
with a `Verify.Goal` and either `some n` for a least threshold or
`none` for impossibility. A failed parse or incomplete profile cannot
prove impossibility. A false result alone gives no counterexample.

For a [client with two imports](../Proofs/Receipts.lean), list each
library before the file that uses it. The checked names include the
literal `../quotas/worker.lorlib` in the client's `use` declaration.
`Receipts.certified` checks the portable budget, payments and final
array alongside the linked header. The optional fourth argument of
`Source.Guarantees` is the public observation and defaults to `.any`.
Here `.suffix [[17,17]]` permits earlier private releases.
[`SendPair.delivered`](../Proofs/SendPair.lean) does the same for
distinct words on the two-message client.
`Receipts.minimum` proves the least cell threshold at a smaller draw.
The [worksheet](Portable.md#send-one-receipt-per-kit) derives both
prices. Keep all included files in the proof target's inputs.

## Try a proof

Run `lake env lean examples/ProofCases.lean` to inspect the
[worked proofs](../examples/ProofCases.lean). For
[`record`](../examples/lib/record.lorlib) the two calls to `post` show
exactly where the counter changes. The proof starts with

```lean
theorem recorded : record.api.certifies records record.provider := by
  apply record.certify
  rintro ⟨(b : Buffer), (m : Saved), (v : Word), _⟩ s
  lorenz_cases
  apply b.reserve_cases 1 s
```

The first goal has a pending ticket and evidence of enough space. The
second has the original buffer and a strict bound on free space. The
remaining proof uses `Buffer.ready_spec` and ordinary Lean simplification.
The booking example shows a width check before reservation and reading a
ticket's width before cancelling it.

For the [encoder](../examples/lib/segmented-delta.lorlib), read the active
payload of `#lorenz_cases advance` as `(buffer, position, previous)`. Its three
projections are `a.fst`, `a.snd.fst` and `a.snd.snd`. A single local
`result` binds the return word and edited buffer of `encodeOne`. Both
guards use the original length because every in-place loan preserves it.
The [proof](../Proofs/Encoder.lean) uses this equation to show how the
count of remaining turns changes. `finish` recovers the current buffer
from either an active or completed handle.

The [reducer](../Lorenz/Proof/Reduce.lean) proposes an equation by evaluating
the existing transformer on symbolic inputs. Lean's kernel checks the
equation before display or use. The [normalization rules](../Lorenz/Proof/Normalize.lean)
move a continuation through a match, expose word comparisons, and use
the branch hypothesis to remove redundant tests. Repeated results can
share a local name in the equation. This leaves the Lorenz bill unchanged.
The command and tactic cover closed procedure exports and a subset of
operations.
For example, a mutable loan can stay as a call to a named helper whose
algorithm still needs its own proof. For an unsupported operation, state
a closed equation for `f.casesOf` and use `kernel_rfl` if it holds by
definitional equality. [The command tests](../tests/Proof.lean) show the
quantified form. Stream proofs use `StreamExport` separately.

## Compose procedure laws

The [Drain](../Proofs/Drain.lean), [Duet](../Proofs/Duet.lean) and
[primed](../Proofs/Primed.lean) proofs follow the imports in the three
Lorenz files from the [paired reader experiment](Resumption.md#pair-two-readers).
There are two questions at each procedure boundary. What does this body
do with its dependencies linked? Which implementation does the next
caller actually select? The answer to the first question supplies a law
for that caller if the linker keeps the body in place. A replacement
needs evidence of its own. In particular, `Primed.fromDrain` requires the
linker to keep Duet's start and step procedures.

The embedding lists each source once in dependency order, with the root
last. A file in `Proofs/` can inspect the step procedure directly.

```lean
import Proofs.Drain
open Lorenz Lorenz.Library

def source : Named.Source :=
  ⟨"duet.lorlib", [("drain.lorlib", Drain.source),
    ("duet.lorlib", include_str "../examples/lib/duet.lorlib")]⟩

def stepPair := vproc "stepPair" from source

set_option maxHeartbeats 4000000 in
#lorenz_cases stepPair using [Drain.takeLast, Drain.stop]
```

A quoted `use` path must match a logical name exactly. The embedding
does no filesystem resolution or normalization. The kernel checks the
listed texts with the ordinary module elaborator, including scope, type
identity and protocol checks. The source fixes the caller, nominal
layout, public contracts and original bindings. You can vary the linked
implementations under those signatures without changing the client proof.

With `using`, the equation stops at direct procedure calls. In the proof
apply `f.certifyLinked`, introduce the inputs and balance, then run
`lorenz_cases using [Drain.takeLast, Drain.stop]`. The tactic exposes a
`g.call` obligation. Choose a law, apply `g.useLaw` with evidence for that
law and prove the continuation for every answer it permits. The names
suggest which objects to use. Lean checks the entire equation, including
the selected implementations. Omitting a required export is an error.
To follow the original bindings into their bodies, start with `f.certify`
and use plain `lorenz_cases`.

The reader laws take an observation `read` from a handle to its remaining
words. On a yield, the old sequence equals the successor's sequence
followed by the yielded word. On completion it is empty. Cancellation
recovers the remaining sequence. The paired reader uses these laws for
**any** `read` and provider environment satisfying them. In particular it
never needs the implementation of the reader's pop. The final
certificates instantiate `read` with the original buffer data.

For example, suppose the first reader yields `x` and successor `u` but
the second finishes. The first yield gives `read a = read u ++ [x.value]`.
The cancellation law gives `left.data = read u`. The author combines these
equalities with `Duet.pushed` to prove that pushing `x` onto `left` restores
the entire original input. Returning zero instead would preserve every
length and fail this proof.

| Proof step | Meaning |
| --- | --- |
| `f.assumes env law` | The implementation actually selected for a call to `f` satisfies the extra law. |
| `f.certifyLinked` | Prove the body of `f` with its own direct calls linked in `env`. |
| `g.useLaw` | Continue after a call to `g` for every output its law permits, any usage and any free-cell balance. |
| `f.assumes_of_linked` | Reuse the linked proof one level higher when `env` leaves `f` in place. |
| `f.assumes_of_replacement` | Supply a proof for the actual replacement when `env` replaces `f`. |
| `f.certifyOriginal` | Recover the ordinary source certificate with the original bindings. |

For a law conditional on entry space, `certifyAt` uses `body.check Eq`
and `useLawAt` applies the law at the precise balance of a `callAt`.
This form currently needs an explicit case equation.
The [forwarding test](../tests/Proof.lean) passes a one-cell reservation's
success condition through a call. Neither rule infers the exact usage of
a provider from its data law.

### When the continuation needs a refund

A `Signature.ReceiptLaw` sees `(output, usage)` from a single call,
including dispatch. It takes the same input and actual free-cell count
as an ordinary data law. The latter is the special case `onOutput`
that ignores usage. A receipt law can compare a particular refusal's
debit with the size of the input it returns intact. A proof about the
output alone cannot justify spending the difference.

* For a checked export `f`, prove `f.certifyReceipt` on `f.receipt x s`.
  Use `f.satisfiesReceipt` to read that certificate on one dispatch.
  `Signature.weakenReceipt` can hide unnecessary implementation detail.
* For direct calls in a source body, prove `f.certifyReceiptAt` with
  `f.body.checkReceipt Eq`. Use `g.useReceiptAt` at the call with a
  proof of `g.assumesReceipt env law`. The continuation receives the
  output and the charge together. Its next free-cell balance is the
  one left by that charge. Include the caller's own dispatch when
  stating its final result.
* For an open Lean program use `Import.withReceipts`. A proof of
  `Import.CertifiedReceipts` covers each slot and the actual first
  matching provider. `Import.substituteReceipts` discharges the
  linked program. Ordinary signature checking alone cannot supply
  these additional proofs.

`Primed.linked` uses just the two Duet laws. `Primed.fromDrain` discharges
both from the Drain laws under the selection conditions above. The result
contains the exact two words the caller pushed and a successor observing
both original sequences. The automatic Lorenz guarantee fixes the exit and
remaining lengths.

## Why the distinction matters

[Two interface regressions](../Proofs/Interfaces.lean) arose during review.
Changing `Stack` to a different owner with the same representation can
leave a theorem on lists true. Adding an unused word argument to a stream
can leave its list-based evaluator unchanged. Both altered programs are
valid Lorenz. The tests prove that the required typed exports cannot be built
from them. A stream proof uses vectors whose lengths come from its checked
signature.

[`Prog.transform`](../Lorenz/Contract.lean) shares sequencing, iteration,
branching and balance propagation between abstract imports and concrete
case proofs. [`Store.casesOf`](../Lorenz/Cases.lean) specializes the primitive
rule to expose actual choices. The soundness theorem connects it to
`Prog.run`. [`Signature.certifies_iff`](../Lorenz/Refinement.lean) reuses the
ordinary price, ownership and postcondition evidence. None of these
proofs run when a Lorenz program executes.

The kernel needs to reduce closed Lorenz source. [`stableSort`](../Lorenz/Sort.lean)
uses explicit length bounds during reduction of the fact checker. Its
proof of equality with Lean's standard merge sort allows the compiled
checker to keep the optimized implementation. See the
[verification boundary](Verification.md) for assumptions about source
and loading.

See also the [experiment and mutation replay](../experiments/library-laws/README.md).
