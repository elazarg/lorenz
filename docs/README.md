# Documentation

For the research program, read the [goal](Goal.md), the
[roadmap](Roadmap.md) and the [model](Model.md). For a worked example
of how one function pays for the next, see [What does a caller buy?](Purchase.md).

Start with the [frame decoder](../README.md#decode-a-frame-on-a-budget),
[write a plugin](Plugins.md) and [reserve a budget](PluginHost.md#serve-a-queue)
for each request.
The download includes
the checker, Node.js hosts, libraries and examples. Use a source checkout
for proof files, experiments, trials, tests and optional LLVM and GPU tools.

## Learn the language

| Guide | What it covers |
| --- | --- |
| [Tour](Tour.md) | Every major feature with commands and expected output |
| [Plugins](Plugins.md) | Write a filter and run it with new data, then [pick a guide by task](Plugins.md#choose-a-guide) |
| [Owning procedures](Owners.md) | Keep or transfer an array, retry a reservation and check the exact receipt |
| [Append between owners](OwnerAppend.md) | Copy or filter a source into a destination, keep both handles and share a grant |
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
| [Fitting a budget](Fit.md) | Keep the client's grant and prove delivery after changing suppliers |
| [Postconditions](Postconditions.md) | Promises about what a procedure returns |
| [Portable](Portable.md) | Pricing a client by hand from public contracts |
| [What does a caller buy?](Purchase.md) | How much a call needs, spends and leaves for the next operation |
| [Prices](Prices.md) | The price table, expression grammar and checker limits |
| [Log](Log.md) | Worked example: a replacement that fails only in a larger pool |
| [Library catalogue](../lib/README.md) | The libraries that ship with Lorenz |

## Compile

| Guide | What it covers |
| --- | --- |
| [Record views](PluginRows.md) | Validate fixed-width input, iterate over records and emit named fields |
| [Typed replies](PluginLookup.md) | Query a host table under a shared call grant |
| [Fallback delivery](PluginDelivery.md) | Check attempt order, credit use and callback failures |
| [Plugin host](PluginHost.md) | Run certified bytes with request budgets, file inputs and callbacks |
| [Plugin compiler](PluginCompiler.md) | Select and trace a WebAssembly build under target limits |
| [Compiler](Compiler.md) | Target budgets, certified WebAssembly and its assumptions |
| [Compiler proof](CompilerProof.md) | Proving a receipt for fixed source files and 153 bytes of WebAssembly |
| [LLVM](LLVM.md) | Using an external optimizer to prove a tighter result bound |
| [GPU contracts](Gpu.md) | Declaring a map and finding native code that fits its register budget |
| [AMDGPU](AMDGPU.md) | Comparing linked GPU code objects and [replaying wave instructions](../experiments/compiler/GFX90A.md) without a GPU |

## Theory and evidence

| Guide | What it covers |
| --- | --- |
| [Exact funding](Funding.md) | Why a funded refusal and guaranteed delivery have different storage thresholds |
| [Model](Model.md) | Ownership, demand and what survives replacement |
| [Verification](Verification.md) | The theorem and premises behind each command |
| [Lean](Lean.md) | Proving laws about Lorenz libraries in Lean |
| [Refinement](Refinement.md) | From a Lorenz source file to an exact functional proof |
| [Goal](Goal.md) | What information should a caller receive from a function? |
| [Roadmap](Roadmap.md) | Current experiments, language design and the path to assembly |
| [Refusal profiles](../experiments/review/partition/README.md) | A real library algorithm, different memory grants and the cost of knowing the payload |
| [Rattle](Rattle.md) | Comparison with Anthropic's Rattle |
| [Research](Research.md) | Related work, evidence about AI authors and real failures, with how each was checked |
| [Blood](../experiments/compiler/BLOOD.md) | How to check replacement implementations and backend decisions |
| [Composition review](../experiments/review/REPORT.md) | Which guarantees survive provider replacement and deployment on fresh inputs |
| [Compiler study](../experiments/compiler/REPORT.md) | Measured instruction costs, counterexamples and [checker limits](../experiments/compiler/LIMITS.md) |
| [Quota study](../experiments/quotas/REPORT.md) | Experiments, failed predictions and a [language survey](../experiments/quotas/SURVEY.md) |
| Author trials | [Observatory](../trials/01-observatory/REPORT.md), [label press](../trials/02-handoff/REPORT.md), [sampler](../trials/03-sampler/README.md) ([ten runs](../trials/03-sampler/runs/opus-5.6/RESULTS.md)), [what is hard](../trials/04-difficulty/RESULTS.md), [building plugins](../trials/05-plugins/RESULTS.md) |
