# What should Lorenz take from agent languages?

*Design review, 29 December 2026*

Our test question was narrow enough to answer experimentally. If a
caller has five units, how can it let an unfamiliar provider use two,
recover the rest, and tell whether the provider completed the job?

We searched for agent languages in three senses. The first programs
deliberation and interaction. The second lets a model produce or
orchestrate executable programs. The third gives programmers, including
AI authors, a way to state, check and exchange contracts. We followed
the resource question into adjacent work on linear types and capability
libraries. This is a design sample. We read papers and project documentation
and ran experiments on Lorenz. We did not benchmark the other implementations.

## Decisions, communication and progress

| Source | Mechanism worth studying | Decision in Lorenz |
| --- | --- | --- |
| [AgentSpeak and Jason](https://jason-lang.github.io/jason/Jason.pdf) | Events trigger plans subject to context conditions. | Make the condition for a successful exit public. Leave plan selection to the caller. |
| [GOAL](https://goalapl.atlassian.net/wiki/spaces/GOAL/overview) and [2APL](https://link.springer.com/content/pdf/10.1007/s10458-008-9036-y.pdf#page=10) | GOAL uses cognitive state and rules for action selection. 2APL includes plan generation and repair. | State a delivery goal separately from the steps taken to achieve it. Test a refusal followed by a change in resources and a retry. |
| [Gwendolen](https://cgi.csc.liv.ac.uk/~lad/pubs/gwendolen.pdf#page=1) | A research language for testing how to model-check the behavior of agents with beliefs, desires and intentions. | Make the operational meaning explicit. Prove claims about the same typed program used to execute a pool. |
| [Jadescript protocol work](https://www.frontiersin.org/journals/computer-science/articles/10.3389/fcomp.2025.1659785/full) | Local session types direct the generation of interacting agent code with protocol obligations. | Use typed outcomes and explicit resumption. A progress proof here concerns one call. There is no global protocol or deadlock theorem. |
| [P](https://p-org.github.io/P/manual/statemachines/) and [Erlang/OTP state machines](https://www.erlang.org/doc/apps/stdlib/gen_statem.html) | P machines exchange asynchronous events. OTP callbacks describe state transitions, postponements and timeouts. | Keep explicit state and recovery paths. An event queue, timer or scheduler would need a fairness and cost model before a resource guarantee could include it. |
| [Pony](https://www.ponylang.io/learn/tutorial/reference-capabilities/passing-and-sharing/) | Transferring an isolated mutable object gives up the sender's read and write access. | Move the share into the call. Check both arms for a second use. The caller retains an independent remainder. |
| [Jac](https://github.com/jaseci-labs/agentic-ai-tutorial) | Walkers carry computation through a graph with typed results passed between stages. | A job can carry a quota and its own state. Lorenz's examples need no implicit graph traversal or persistent graph store. |

## Agents as program authors and as components

| Source | Mechanism worth studying | Decision in Lorenz |
| --- | --- | --- |
| [Pel](https://arxiv.org/abs/2505.13453) | A small grammar for constrained generation and capability control. | Give the common conditional split a short spelling. Compare it against its expansion using ordinary choices and products. Both go through the same checker. |
| [Thera](https://github.com/thera-lang/thera/blob/main/README.md) and [AICore](https://github.com/keaz/aicore) | These language projects target agent authors, emphasizing explicit errors, types and ownership. | A shortage returns a value with its owner. The CLI distinguishes refusal, admission failure and unmet promises. Project goals alone give no evidence of improved author performance. |
| [AILANG](https://ailang.sunholo.com/docs/vision) | Named effects can have declared limits. A caller can be charged the callee's public allowance. | Use the public bill to reserve enough execution resources. Settle actual quota consumption independently, so a caller can reuse an unused unit. |
| [Language-Based Agent Control](https://arxiv.org/abs/2605.12863) | Generated programs must typecheck in the policy context of the surrounding program. | Apply one authority invariant to local procedures, selected replacements and nested calls. Check unused branches too. Let the runner supply an independent ceiling on initial grants. |
| [ETAS](https://arxiv.org/abs/2607.17780) | Effect requests remain observable through handlers. Trace specifications can constrain order. | Preserve the spend event through calls and recovery. Compare aggregate debits separately from array data. Lorenz's totals deliberately forget request order. |
| [Agent Contracts](https://arxiv.org/abs/2601.08815) | The proposed framework combines success criteria and multidimensional budgets with conservation under delegation. | State an equality for each resource name. Test a provider that stays inside its allowance while doing no useful work. |
| [Proof-oriented programming with F*](https://fstar-lang.org/papers/PoP-ART.pdf) | Small tests against specifications expose weak or incomplete statements. | Keep the idle provider, altered shares and missing progress conditions as controls. Check the theorem assumptions and replay the tests. |

These references informed the questions on public contracts and evidence.
The experiments make no use of their reported performance figures. The language projects and preprints above are
design references with different maturity levels.

## Resources as values

| Source | Mechanism worth studying | Decision in Lorenz |
| --- | --- | --- |
| [Ceptre](https://www.cs.cmu.edu/~iliano/projects/ripple/inc/dl/aiide15.pdf) | Linear logic rules consume and produce pieces of state in a simulation. | Use stock assembly as a test independent of messaging. A failed attempt must restore both ingredients. |
| [Granule](https://granule-project.github.io/granule.html) | Graded types express quantitative constraints on the use of values. | Keep the unit name in the type. Track a changing natural balance in the owner and derive intervals from contracts. |
| [Nomos](https://arxiv.org/abs/1902.06056) | Session types, amortized resource analysis and linear assets address separate obligations. | Keep Lorenz's storage potential, execution funding and spendable assets separate. Test temporary storage during a transfer. |
| [Move abilities](https://move-language.github.io/move/abilities.html) and [Sui balances](https://docs.sui.io/references/framework/sui_sui/balance) | Copy and drop are permissions. Balances indexed by asset type support splitting and joining. | Disallow copying or dropping a quota. A split has a typed shortage outcome. Only the outer boundary can introduce an amount. |
| [Agoric ERTP](https://docs.agoric.com/guides/ertp/purses-and-payments) | Brands distinguish units. A purse can supply a payment for transfer. | Distinguish `Calls` from `Bytes` even at identical balances. A tag in Lorenz is a static name with one pool grant, without a runtime issuer or authentication mechanism. |
| [Tokio semaphore permits](https://docs.rs/tokio/latest/tokio/sync/struct.SemaphorePermit.html) | Splitting may fail. Merging requires a common semaphore. | Refuse an oversized request without losing any units. Reject a cross-name merge during elaboration. Verify reuse of a slot by requiring zero spending. |

## Follow-up comparisons after the worker experiments

When we tested what a payment buys, we returned to the question of
what a provider actually undertakes to do. These comparisons interpret
the [session result](../../Proofs/Session.lean) and its limits.

| Source | Mechanism worth studying | Consequence for Lorenz |
| --- | --- | --- |
| [AGENT0](https://jmvidal.cse.sc.edu/library/shoham91a.pdf) | The interpreter distinguishes message acts and models commitments as part of an agent's state. | A request, its acceptance and delivery are distinct observations. Our worker records acceptance by spending one unit and commits to returning the accepted message in the log. |
| [SARL capacities](https://www.sarl.io/docs/official/lang/aop/Capacity.html) and [skills](https://www.sarl.io/docs/official/lang/aop/Skill.html) | An agent can change the skill that implements a capacity. | The session theorem permits a different conforming provider at each call. Its hypothesis is that each implements the shared contract. Loading code dynamically would need its own check. |
| [LMQL](https://arxiv.org/abs/2212.06094) | Constraints and control flow guide inference and can reduce calls. | Keep the output obligation independent of the number of debits. In Lorenz, checking the count alone let a provider write a wrong word. |
| [SGLang](https://arxiv.org/abs/2312.07104) | Generation and parallelism primitives interact with a runtime that reuses cached attention state. | A call count alone cannot price the cost of inference. Lorenz prices its own steps and storage, with a separate unit for a logical request. |
| [Dafny sequences](https://dafny.org/dafny/OnlineTutorial/Sequences.html) | Immutable sequences support indexing, slicing and concatenation. | Specify delivery by concatenation with the old log. Lorenz can track a bounded suffix while leaving the old log abstract. |

## What survived the comparison

Lorenz already had linear contexts, explicit choices, reservations, checked
prices, replacement, and resumable state. The new primitive idea is
**a quantity that travels under those same rules**. This costs one new
owner type and three application operations. A conditional split is
derived syntax. Two additional boundary operations introduce and recover
grants. The [experiments](REPORT.md) then motivated better word analysis
and multi-condition exit guards that apply to other Lorenz owners too.
Two direct tests of contract strength led to
[ordered sequence suffixes](../../docs/Postconditions.md#appending-words)
and [excluded exits](../../docs/Postconditions.md#excluding-an-exit).
A delivery promise now distinguishes correct payment from a write of
the wrong message. The difference is observable without exposing the
representation of the worker. The [release experiment](REPORT.md#which-releases-survive-replacement)
then separated a promise about the last result from a promise about every
buffer released along the way.

A planning engine, stochastic model calls, messaging transport and a
distributed runtime would each introduce assumptions outside the present
proof. The decision to omit them is testable. Revisit it when a workload
needs an environmental action, communication order or liveness property
that cannot be observed with the current sequential model.
