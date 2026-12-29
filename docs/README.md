# Documentation

New here? Read the [project README](../README.md), then follow the
[tour](Tour.md) with a built checker.

## Learn the language

| Guide | What it covers |
| --- | --- |
| [Tour](Tour.md) | Every major feature with commands and expected output |
| [Plugins](Plugins.md) | Open input, metered host calls and checked WebAssembly loops |
| [Pool](Pool.md) | Named pools, linear types and procedures |
| [Scalar](Scalar.md) | Word helpers and exact result promises |
| [Compile-time evaluation](Comptime.md) | Metered constants, assertions and file-local references |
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
| [Library catalogue](../lib/README.md) | The libraries that ship with Lorenz |

## Compile

| Guide | What it covers |
| --- | --- |
| [Compiler](Compiler.md) | Target budgets, certified WebAssembly and its assumptions |
| [Compiler proof](CompilerProof.md) | Proving a receipt for fixed source files and 153 bytes of WebAssembly |
| [LLVM](LLVM.md) | Using an external optimizer to prove a tighter result bound |
| [GPU contracts](Gpu.md) | Declaring a map and finding native code that fits its register budget |
| [AMDGPU](AMDGPU.md) | Comparing linked GPU code objects and [replaying wave instructions](../experiments/compiler/GFX90A.md) without a GPU |

## Theory and evidence

| Guide | What it covers |
| --- | --- |
| [Model](Model.md) | Ownership, demand and what survives replacement |
| [Verification](Verification.md) | The theorem and premises behind each command |
| [Lean](Lean.md) | Proving laws about Lorenz libraries in Lean |
| [Refinement](Refinement.md) | From a Lorenz source file to an exact functional proof |
| [Goal](Goal.md) | The research question and the commitments for 0.1 |
| [Rattle](Rattle.md) | Comparison with Anthropic's Rattle |
| [Research](Research.md) | Related work, evidence about AI authors and real failures, with how each was checked |
| [Blood](../experiments/compiler/BLOOD.md) | How to check replacement implementations and backend decisions |
| [Composition review](../experiments/review/REPORT.md) | Which guarantees survive provider replacement and deployment on fresh inputs |
| [Compiler study](../experiments/compiler/REPORT.md) | Measured instruction costs, counterexamples and [checker limits](../experiments/compiler/LIMITS.md) |
| [Quota study](../experiments/quotas/REPORT.md) | Experiments, failed predictions and a [language survey](../experiments/quotas/SURVEY.md) |
| Author trials | [Observatory](../trials/01-observatory/REPORT.md), [label press](../trials/02-handoff/REPORT.md), [sampler](../trials/03-sampler/README.md) ([ten runs](../trials/03-sampler/runs/opus-5.6/RESULTS.md)), [what is hard](../trials/04-difficulty/RESULTS.md), [building plugins](../trials/05-plugins/RESULTS.md) |
