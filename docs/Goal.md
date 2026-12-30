# A compositional language for resource use

**A caller should be able to establish what it can accomplish with a
budget from the contracts of the functions it calls.** It should be able
to use the result and the remaining resources in the next call, even
when an allocation or a request was refused.

Lorenz is a research project in general-purpose programming language
design. The [roadmap](Roadmap.md) orders the work. The [model](Model.md)
records what we can already explain.

## What should cross a function boundary?

Consider a worker with a log and a call credit. It can deliver a message
or return the unchanged worker. The caller will try a backup only on
refusal. A single worst-case price may charge for both the expensive
delivery and the backup, even though they cannot happen together.

A useful contract relates four things.

- **Entry.** What must be available to start and finish the call?
- **Outcome.** What result, effect or refusal can the caller observe?
- **Transfer.** Which owners, permissions and balances come back in
  each outcome? What remains live or committed elsewhere?
- **Continuation.** What can the caller fund next, given what it learned?

The [worker](Purchase.md) and [two-owner append](OwnerAppend.md) are
running examples. The language should let us state the same law once
when two examples have the same resource behavior.

## What does “best possible” mean?

Fix the public inputs, the observations allowed by the interface and
the class of callers. Compare two descriptions by the questions those
callers can answer. If dropping a fact changes an answer, exhibit a
caller that distinguishes the descriptions. If every caller gets the
same answer, try to prove that the smaller description suffices.

For one fixed execution, [peak demand and signed net debit](Model.md#what-must-the-caller-have-available)
already characterize funding against every future demand. When the
result determines the next operation, [one common peak and the worst
debit per result](Model.md#when-the-reserve-depends-on-the-result)
suffice for a fixed set of paths. When storage affects control flow, the
set of possible results may itself depend on the grant. Generalizing
the fixed-execution result is the central research question.

Keep three claims distinct. An **exact** contract answers both ways.
A **safe bound** may turn away work that would fit. An **inconclusive
check** establishes neither affordability nor impossibility. Record
where information was lost and why. A provider's promise should state
whether the guarantee covers every implementation satisfying the
interface or only the [linked program](Modules.md#portable-admission).

## Who does the proof work?

Assume language models can supply extensive annotations, invariants,
proofs and candidate optimizations. Let that assumption widen the space
of designs we try. People still need to understand the public promise,
including what counts as success. Keep proofs independently checkable,
measure verification cost and test whether an incorrect implementation
could still satisfy the specification.

The [author trials](../trials/05-plugins/RESULTS.md) test one way of
writing programs. The [supplier study](../experiments/review/suppliers/RESULTS.md)
shows why passing a price check alone leaves the result in doubt.
Neither sets the limits of the language.

## Where should the information go?

Carry the source contract and its evidence through lowering. At each
representation, record which quantities remain exact, which have bounds
and which are still unknown. A target can use those facts to choose an
implementation and justify tighter claims. A validated fact about the
source can flow back to callers. A machine-specific cost stays attached
to its target and assumptions.

The long-term goal extends through assembly. The [LLVM example](LLVM.md)
already demonstrates one part of the loop. A compiler proposes a
simplification, the checker proves it implements the original helper,
and the caller can use a stronger result bound. A source step, a
machine instruction and elapsed time remain different quantities.
