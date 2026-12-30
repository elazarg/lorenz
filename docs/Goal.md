# What would make Lorenz useful?

Can an unfamiliar author predict a budget from public contracts, then
keep the same client when a provider changes? A reviewer should be able
to check the calculation by hand and reproduce a failure. We study AI
authors. The [observatory pilot](../trials/01-observatory/REPORT.md) and
[label press pilot](../trials/02-handoff/REPORT.md) each cover one
first attempt. The second includes cancellation, refusal and a
[hand calculation](Portable.md) from the generated public interface.

The [mathematical model](Model.md) connects ownership, peak requirements,
per-name conservation and the quantifiers in a delivery claim.
Start with the [sample log](Log.md). Check the cost of admission, then
ask whether **every** sufficiently large pool delivers the requested
records. A provider that always refuses can meet an upper bound. Exact
delivery needs an explicit goal. The [public results](Quotas.md#which-drops-count)
can be fixed across replacement, even when the client releases each
array before starting the next call. The linked check can also inspect
the entire release history.

The [worker example](../experiments/review/batch/README.md) validates a
binary batch, queries a snapshot and either appends a report or accounts
for a refusal. The [roadmap](Roadmap.md) records the decision to pause
feature development. The following commitments describe the prototype.
We have yet to show that an outside caller would adopt it.

## Five commitments for 0.1

1. **One language.** Use the [same rules](Prices.md) to price words,
   arrays, loans and linear owners. Include the cost of failure, cleanup
   and the [next call on a suspended owner](Resumption.md).
2. **Replace providers.** Fix the interface first. Check both providers
   against it, reject weakened promises, and distinguish [portable
   admission](Modules.md#portable-admission) from the data each delivers.
3. **Explain failures.** Identify a failing promise, budget or storage
   interval and give a reproducible case. Distinguish a charged refusal,
   insufficient funding and an inconclusive checker run.
4. **Test the public workflow.** Freeze the tools and guides. Separate
   design, authorship and scoring. Keep the first prediction and program,
   then check data, charges and cleanup with a faulty provider as a control.
5. **Keep evidence replayable.** Pin the toolchain, test against
   independent models and [audit the proof dependencies](Verification.md).
   State exactly what is trusted between source text and checked terms.

The current target is checked library code. A Lorenz step carries no claim
about elapsed time on a machine. The `pre-greenfield` snapshot preserves
the original trials, pipes, terminals, task slots and hardware studies.
See the [migration notes](Tour.md#earlier-programs) for the comparison.

## Can a caller delegate a bound?

The [quota study](../experiments/quotas/REPORT.md) tests a third question.
Can a client limit a replaceable provider to two calls and recover
anything left? The [language survey](../experiments/quotas/SURVEY.md)
compares agent programming, languages for agent authors and resource
typing. The [guide](Quotas.md) shows the resulting ownership rules.
These experiments and proofs test the design. The effect on first-time
authors remains an open empirical question. The
[two-channel sampler](../trials/03-sampler/README.md) supplies a
separate public packet, reference solution and scoring procedure
for that test. One AI model [passed it in ten of ten fresh runs](../trials/03-sampler/runs/opus-5.6/RESULTS.md).
That is too easy to show where authors go wrong. A [wider study](../trials/04-difficulty/RESULTS.md)
of 86 tasks and three models does show it for the weakest model. No person has tried either.

## From a public bill to an executable

[Comparing Lorenz with Anthropic’s Rattle](Rattle.md) separates the space
needed for a result from the resources needed to run the program. It
proposes a compilation experiment using Lorenz’s ingest client.

The [owning frame experiment](../experiments/review/owners/README.md)
checks a different client from the exported procedure through the
compiled implementation. It separates the grant for delivery, the cost
of the implementation, and the host's decision to accept the result.
[Automatic compilation](Owners.md) now derives the translation from the
typed procedure for a dense array, including an insertion that grows
the array and rewrites old words. The same length can give different
admission decisions. [The frame encoder](Owners.md#retry-a-frame-reservation)
also compiles directly. One measured pass covers retries without
changing their source charges. The [comparison](../experiments/review/owners/compare.py)
checks the result and measures what each implementation does on the same grants.
