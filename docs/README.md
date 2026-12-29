# Documentation

New here? Read the [project README](../README.md), then follow the
[tour](Tour.md) with a built checker.

## Learn the language

| Guide | What it covers |
| --- | --- |
| [Tour](Tour.md) | Every major feature with commands and expected output |
| [Pool](Pool.md) | Named pools, linear types and procedures |
| [Scalar](Scalar.md) | Word helpers and exact result promises |
| [Loan](Loan.md) | Array loans and checked positions |
| [Stream](Stream.md) | Streams, cursors and atomic writes |
| [Resumption](Resumption.md) | Suspending, resuming and cancelling work |
| [Quotas](Quotas.md) | Delegating, spending and returning named allowances |
| [Source](Source.md) | Structural notation for the core language |

## Publish and replace libraries

| Guide | What it covers |
| --- | --- |
| [Modules](Modules.md) | Imports, published prices and provider replacement |
| [Postconditions](Postconditions.md) | Promises about what a procedure returns |
| [Portable](Portable.md) | Pricing a client by hand from public contracts |
| [Prices](Prices.md) | The price table, expression grammar and checker limits |
| [Log](Log.md) | Worked example: a replacement that fails only in a larger pool |
| [Library catalogue](../lib/README.md) | The libraries that ship with V |

## Compile

| Guide | What it covers |
| --- | --- |
| [Compiler](Compiler.md) | Target budgets, certified WebAssembly and its assumptions |

## Theory and evidence

| Guide | What it covers |
| --- | --- |
| [Model](Model.md) | Ownership, demand and what survives replacement |
| [Verification](Verification.md) | The theorem and premises behind each command |
| [Lean](Lean.md) | Proving laws about V libraries in Lean |
| [Refinement](Refinement.md) | From a V source file to an exact functional proof |
| [Goal](Goal.md) | The research question and the commitments for 0.1 |
| [Rattle](Rattle.md) | Comparison with Anthropic's Rattle |
| [Quota study](../experiments/quotas/REPORT.md) | Experiments, failed predictions and a [language survey](../experiments/quotas/SURVEY.md) |
| Author trials | [Observatory](../trials/01-observatory/REPORT.md), [label press](../trials/02-handoff/REPORT.md), [sampler](../trials/03-sampler/README.md) |

[reviews/](reviews/) holds three dated reviews from 16 December 2026. They
describe earlier revisions, and many of their findings have since been fixed.
