# Research roadmap

[The goal](Goal.md) is a compositional language for resource use.
Work from semantics to contracts to language design, then carry those
contracts through compilation to assembly. Use programs to challenge
each step. A failed prediction is a reason to revisit the model.

## 1. Now — what must a function tell its caller?

Start with [the worker and its backup](Purchase.md). At the same
21-step grant, growing a full 12-word log can spend all 21 steps.
A refused resize requires 19 to be available but spends only seven.
A caller that needs 14 steps **only on refusal** can afford either
outcome. Adding the delivery cost to the fallback price would ask
for 35.

**Established for a fixed set of paths.** [The replacement criterion](Model.md#when-the-reserve-depends-on-the-result)
extends the fixed-path calculation to a caller that sees the result and
chooses a reserve accordingly. One common peak and the largest debit
for each possible result suffice. A new result can also break a budget.
The [worker proof](../Proofs/WorkerFunding.lean) covers the original
implementation for arbitrary full log lengths with positive credit.

**Current question.** What if the caller knows the storage grant before
choosing a step budget? Raising the refusal peak from 19 to 21 leaves
every common budget unchanged when both results are possible. When
storage rules out delivery, 19 and 21 become distinguishable. This
[small counterexample](../Proofs/WorkerFunding.lean) gives the next test.

1. Index the set of possible outcomes by the caller's public information.
   Start with a range of free cells. Compare exact knowledge, a lower
   bound, and a grant the caller can choose.
2. Compose two calls. Keep the returned buffer's capacity, credit and
   live footprint tied to the outcome when computing the next grant.
   Check against [the existing failover proof](../Proofs/Failover.lean).
3. Determine which facts the caller can forget without changing any
   answer. For each necessary fact give a distinguishing caller. Keep
   [guaranteeing delivery](Funding.md) separate from funding a refusal.

## 2. Next — compose the contracts

Use the same model for a sequence, a choice, a loop and a provider swap.
For each, predict the result, entry requirement and residual resources
from interfaces alone. Compare with a linked execution and identify
each gap. Measure both unnecessary reservation and missing guarantees.

| Stress case | Question |
| --- | --- |
| [Payment and failover](Purchase.md) | Can the backup spend the refund while the primary keeps its log? |
| [Repeated appends](OwnerAppend.md) | Does the next call see the right capacity, spare space and retained ownership? |
| [Closed pools](Funding.md) | Can the contract predict every change of outcome across grants? |
| [Stable partition](../experiments/review/partition/README.md) | Which promises survive when the caller knows only the length, or can choose less scratch? |
| [A compiled worker](../experiments/review/batch/README.md) | What survives a policy change when lookups, publication and the retained audit all matter? |

Use a simpler calculation as a control. In the partition experiment,
choosing the cheaper endpoint was optimal on all 54 larger test inputs.
In a constructed case only an intermediate grant fit. Both results
matter when deciding which distinctions to keep.

## 3. Express the laws in the language

Look for a common interface across the cases above. Try to express it
in [Lean](Lean.md) first. Use generated annotations and proofs freely.
Keep the client-visible specification short enough to review. Add or
change syntax when a recurring law needs a direct expression. Replace
an existing construct if a simpler rule covers its useful cases.

Test with two implementations that use different algorithms, a caller
that sees only the public promise and a deliberately faulty supplier.
In the [previous trial](../experiments/review/suppliers/RESULTS.md),
three of eight first drafts and all eight finals fit the budget. Only
two finals proved matching behavior. Both produced the reference bytes.
A useful improvement would cover genuinely different implementations
while still rejecting a cheap provider that returns the wrong result.

## 4. Carry information to concrete targets

For each lowering step, write down the input facts, their representation
in the output, the proof that connects them and the optimization they
enable. Preserve ownership, liveness, loop bounds, result ranges and
conditions for effects when relevant. Document any weakening.

- **Source to intermediate representation.** Keep the relation between
  input, path, charge and output available to later passes.
- **Optimization.** Let a compiler or solver propose an implementation
  under a target budget. Check the proposal against the source contract.
  [LLVM](LLVM.md) and [target selection](Compiler.md) are working examples.
- **Assembly.** Connect physical storage, register use, instruction
  counts and other target quantities to the carried facts. State the
  hardware assumptions. The [GPU work](Gpu.md) is an early experiment.
- **Feedback.** Return a proved source fact or a target-specific
  constraint to the caller. Preserve its scope. Never use a proposed
  guarantee as a premise of its own proof.

The acceptance test is a source program whose propagated information
changes a concrete target decision. Show the resulting cost, the
correctness argument and a nearby budget that fails. Continue checking
the emitted artifacts against source and executing them on independent
engines. [Verification](Verification.md) records the current boundaries.

## How to run each investigation

Write the claim and a way it could fail before tuning the implementation.
Use a minimal counterexample and a realistic program. Keep the initial
result, separate later repairs and replay both successes and refusals.
Distinguish a limitation of the theory from a limitation of the proof
search or compiler. Update this roadmap when the evidence changes.
