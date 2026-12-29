# Can compilation discharge a checking obligation?

This is a prospective test on the existing Lorenz checker. Keep that checker as
a comparison. Record mistaken predictions, counterexamples, changes to the
model and the commands to reproduce them in the report.

## Hypotheses

1. A linked closed pool is a function of its opening allowances. We can
   specialize all other state away while preserving admission, the entire
   Lorenz charge and **every admitted event**, including the exact refusal
   distances, grant movements and drop capacities. Test ingest at 50 steps
   and two frames. Seven cells should pass, nine fail and eleven pass.
   At 56 steps both nine and eleven deliver. Their histories should differ.
2. The interface can drive a second implementation on runtime words. If
   narrowing a value or choosing a machine operation depends on an input
   fact, prove the fact. Try wrapping arithmetic, equal operands, nonzero
   tests, zero divisors and shift counts around 32. Include a helper with
   a true result bound the original checker cannot establish and a nearby
   false bound it must continue to reject.
3. Search for code under simultaneous constraints. I expect a case where
   a branch saves executed instructions and a straight-line selection
   saves control depth. Recheck the chosen bytes using the original
   program. Tighten one limit by one unit and test failure or replanning.
   A failed search only covers the examined plans.
4. A consumer can check the same claim without trusting the optimizer.
   Change a constant, branch, type, data record, budget or source provider
   independently. A changed behavior must fail validation. Also test
   truncation, trailing bytes, exhausted checker work and missing grants.

## Evidence

* Prove the correspondence for **all** inputs in the stated ABI in Lean,
  including the target budget required to finish, and audit its axioms.
  Keep source work and target work distinct. State host assumptions.
* Decode the emitted bytes. Independently validate and run real modules
  in a WebAssembly engine. Compare against the reference evaluator on
  interval boundaries, extreme unsigned inputs and seeded generated cases.
  Include refusals, admission holes, cleanup and unused quotas.
* Measure module bytes, operand and control depth, storage and instruction
  counts under an explicit convention. Distinguish structural ceilings,
  observed maxima and proven minima. Do not infer elapsed time or native
  stack consumption.
* Re-run the language tests and earlier study controls. A change to an
  existing verdict needs an explanation and a reproducible witness.

## Design precedents

[Rideau and Leroy](https://xavierleroy.org/publi/validation-regalloc.pdf)
separate the choice of a register assignment from its checked validation.
[Souper](https://arxiv.org/abs/1711.04422) searches for cheaper equivalent
computations. Lorenz needs a further connection from a successful search back to
the caller's proof. The selected binary target is a small fragment of the
[WebAssembly core specification](https://www.w3.org/TR/wasm-core-1/).
The [ingest experiment](../../docs/Rattle.md) supplies the application-level
observations. The source contracts and the binary format are independent
constraints on the same code generator.
