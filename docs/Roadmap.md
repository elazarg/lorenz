# What does a budget buy?

**Decision, 30 December 2026.** Keep Lorenz as a working research
language. Maintain the proofs, compiler, examples and downloads. Freeze
language expansion and stop developing the separate Wasm instruction
checker into a general deployment tool. The [outside test](../experiments/review/outside/RESULTS.md)
fell short on coverage. We found no reason to rewrite the core.

The strongest result is an exact answer to a question about refusal.
**If a larger memory grant lets a program start more work, which grants
still pay for the result I need?** The answer can be several disjoint
intervals. The practical value depends on who controls the grant and
what the caller knows.

## What would change the decision?

Start with one existing caller, its current implementation and a
decision it needs to make. Answer these questions before changing
the language or checker.

1. **What is known before the call?** Record public lengths, retained
   state, the possible grants and who chooses them. Prefer a case in
   which the caller must accept a range of grants and retained data
   changes what the next call can afford.
2. **What must survive a refusal?** Specify the output or reply, which
   effects are already permanent and what the next call inherits. A
   bound can hold even for a provider that always refuses.
3. **What does the simplest implementation achieve?** Try a fixed
   grant, a table, or fuel with deferred publication under the same
   conditions. Count useful results, discarded work, idle capacity,
   callbacks and host costs. Include the work of obtaining input facts.
   Stop if the simpler implementation meets the requirement as well.

Reopen **language design** when an outside author needs a guarantee the
simpler approach cannot supply and can use it across a provider change.
Reopen **Wasm tooling** when an actual host's meter matches the proof
and a proof changes admission because aborting or deferring effects
is unacceptable. Until then, defer GPU work, new owner forms, further
payment variants and new AI author trials. We have no adoption study
or outside deployment.

## The result worth keeping

For a closed program with a completed profile, [`funding_iff`](../Lorenz/Profile.lean)
gives necessary and sufficient funding conditions over **every** pool
at or above a floor. [`least_storage`](../Lorenz/Require.lean) also
checks goals such as the data delivered and quotas spent. It can rule
out every possible floor. Try the example in the download.

```sh
./lorenz explore examples/ingest.lor 7
```

At 50 steps, 7–8 cells work, 9–10 fail, and 11 or more work again.
The retry succeeds at nine cells and costs extra steps. This is a
source-level result. [A step](Prices.md) has no fixed duration.

An [experiment with libstdc++](../experiments/review/partition/README.md)
found an interior peak in move counts on 874 of 1,077 inputs. A Python
translation of the algorithm supplied each branch price. Lorenz computed
the intervals. The link to the real C++ implementation is empirical.
Three things limit the practical claim.

- A host that can withhold scratch can always repeat its old choice.
  The cheaper endpoint matched the best grant on all 54 larger test
  inputs. A deliberately constructed [exception](../experiments/review/partition/README.md#after-seeing-the-results-can-the-host-just-pick-an-endpoint)
  shows why this shortcut sometimes fails.
- The model knows all the readiness bits. With [only the length](../experiments/review/partition/README.md#can-the-caller-decide-from-length-alone),
  two different 4,096-record batches rule out every fixed grant under
  the example's 10,500-move allowance.
- Scratch is released after each call. For sequential calls with the
  same capacity a table and addition suffice.

## Why stop the Wasm effort?

The downloadable compiler checks Lorenz programs. The following
[source-tree experiment](../experiments/compiler/ceilings/README.md)
asks whether ordinary C compiled to Wasm can get a guest instruction
budget without changing the source language.

| Evidence | What we learned |
| --- | --- |
| [First comparison](../experiments/review/ceilings/RESULTS.md) | Two experimental analyses priced all eight C payment policies below Lorenz at all 513 lengths. Both priced only two of four new submissions. A later repair reached four. The primary result missed its threshold. |
| [Lean proofs on known bytes](../experiments/compiler/ceilings/README.md) | After seeing the programs we proved ceilings for all ten distinct binaries. [WABT replay](../experiments/compiler/ceilings/WABT.md) covered 44 loop back edges. [Wanalyze](../experiments/compiler/ceilings/Wanalyze.md) recovered symbolic costs on all ten, leaving iteration counts to supply. |
| [Three length formulas](../experiments/compiler/ceilings/Prices.md) | Three hand-derived formulas checked in Lean reduced total reservations by 20.9–25.6% against coarse size classes on the test mixes. This measures reserved capacity. Throughput was unmeasured. |
| [Shopify runner fixtures](../experiments/compiler/ceilings/Host.md) | All 18 validated, none matched the reader. The target entry and charging rules differ. These are compatibility fixtures from one project. |
| [Ten outside functions](../experiments/review/outside/RESULTS.md) | The reader refused eight. At most two could pass, and the search proved neither. On 280 test calls the proof policy skipped all, plain fuel completed 128 and a measured estimate completed 132. |

The proof bounds guest work even on a prefix ending in a trap. It
cannot promise useful completion. The queue kept output private until
normal return. With no certified entries the fuel stopping rule held
automatically. The test establishes a coverage limit under ordinary
compiler settings. It cannot tell us whether restricting the source
language would be worthwhile.

## What survives a provider change?

The [warehouse pilot](../experiments/review/booking/RESULTS.md) gave
eight successful handoffs with little algorithmic variation. After
seeing the programs we tested all 64 pairings. Comparing published
prices admitted 12. Checking [the provider's body](Fit.md) admitted
61, all of which also passed [behavioral matching](PluginReplacement.md#require-identical-behavior-on-every-input).
The [remaining three](../Proofs/BookingRefusals.lean) really exceed
the clients' budgets at 24 low-stock bins. Replay the comparison in
the download with `python3 -B experiments/review/booking/fit.py ./lorenz`.

In a [frozen supplier trial](../experiments/review/suppliers/RESULTS.md)
eight AI sessions each wrote the same policy in Lorenz and C. Every
final implementation passed the example oracle. Three of eight Lorenz
first drafts fit the client's budget. All eight finals fit, but only
two installed with `--fit --same`. Both produced the reference bytes.
The checker could not prove equivalent offers for the six other
implementations.

C used fewer guest instructions on all 48 paired workloads. In 23 of
48 Lorenz runs the ceiling exceeded ten times the actual work. A
single input length can describe one payee or 256. There is no
evidence here that humans can review suppliers faster.

## Run the retained storage example

```sh
LORENZ=./lorenz node experiments/review/batch/window.mjs
```

A [synthetic payment worker](../experiments/review/batch/README.md)
checks a snapshot and appends a report to a retained audit. With four
fresh bytes there can be up to two payees. Give the owner 47 steps,
20 cells and two frames. With two payees it starts a write it cannot
finish. The [compiled planner](../examples/compiler/batch-window.lorlib)
offers 19 cells and guarantees a reply before seeing the payload. One
payee fits. Two get a storage refusal with nine steps returned. With
66 steps both writes fit. The [composition proof](../Proofs/BatchRespond.lean)
covers every report size up to the bound.

The [account](../Proofs/BatchAccount.lean) includes failed queries.
[Provider selection](../Proofs/BatchChoices.lean) optimizes the certified
target price within a fixed set. [A metered C worker](../experiments/review/policy-control/README.md)
matches all four policies on 150 requests. Its table wins on three of
six workloads. The two-slot Lorenz policy wins on the other three.

The host still stages messages, answers lookups and implements the
sink. [Instruction proofs](../Lorenz/Plugin/DirectDispatch.lean) cover
complete direct word guests with the default publication port. The
pipeline has [admission proofs](../Lorenz/Plugin/Pipeline/Admission.lean)
and [lookup checks](../Proofs/AllowanceRowsQueries.lean), with helpers
still modeled at a higher level. See the [engine comparisons](../experiments/compiler/talos/README.md),
[verification boundaries](Verification.md) and [prior work](Research.md).
