# A model of resource handling

A client gives a worker two call credits and a log. The worker can
accept both messages, only the first, or neither. What should the
client be able to prove before seeing the worker's code?

The [two-message example](../examples/quotas/pair.lor) separates four
questions. Who owns the credits? How much room does the computation
need? What does one payment buy? Which claims survive replacement?
Here are the rules behind the answers. The notation below abbreviates
the Lean definitions. The [verification map](Verification.md) gives
the detailed proof boundaries.

## Who owns a value?

Write `p ∶ A → B` for a [typed command](../Lorenz/Core.lean) with input
layout `A` and output layout `B`. The compiler also supplies a
[shape proof](../Lorenz/Interface.lean) connecting the accounts of those
layouts to each primitive. A source context becomes a product of its
live values. A sum carries exactly one alternative.

| Given | Permitted composition |
| --- | --- |
| `p ∶ A → B` and `q ∶ B → C` | Run `p` then `q` to obtain `A → C`. |
| `p ∶ A → B` | Run it on the first part of `A × R` and return `B × R`. |
| `p ∶ A → C` and `q ∶ B → C` | Match `A + B` and run the selected arm to obtain `C`. |
| `p ∶ A → A` | Repeat it a bounded number of times. The values can change at every visit. |

Reordering a product preserves its values. No structural rule copies
an owner or erases one. There are explicit ways to read a word,
consume a share, return a buffer and cancel a job. Both arms of a
choice must account for their owners. This holds even when a later
analysis proves that one arm is unreachable.

For each name `t`, let `Uₜ(x)` be the sum of its balances in `x`.
On a product add the two quantities. On a sum use the selected arm.
A seal changes which observations a client can name. It leaves the
underlying accounting intact.

A split of a balance `b` by `n` returns either `left(b−n,n)` when
`n ≤ b` or `right(b)` otherwise. Both preserve the sum. A spend consumes
its owner and records the debit. A merge consumes two owners of one
type and returns one with their combined balance. A zero balance
still has an owner. Pure edits preserve both the sum and the number
of owners per name.

The [local conservation theorem](../Lorenz/Accounts.lean) for the event
history `T` of a call from `x` to `y` is

```text
Uₜ(x) = Uₜ(y) + spentₜ(T)
```

If `x` contains only two units of `t`, the provider and all its
callees together can spend at most two. This bound would be false
with a second source of units in `x`. Only the pool boundary can issue
grants or settle a return. At this boundary the equality becomes
`grantₜ = spentₜ + returnedₜ`. [Replay](../Lorenz/QuotaDemand.lean)
checks the order as well. A history that spends an unissued unit and
receives a grant later can balance at the end but fail at a prefix.

### The resources held aside by the caller

A call receives only its arguments. A sibling value can stay live in
the caller while the call runs. Its resources count toward the global
total even though the callee cannot use them. This is the **frame** in
the [frame rule](../Lorenz/Frame.lean). It differs from the frame
charged for the lifetime of a call.

Two proof rules capture this distinction.

* `Shape.frame` lifts a law about the entry and exit totals, usage,
  ordered events and authority from primitives to a whole program.
  Prove the law survives dispatch, ticks, composition, adding the same
  sibling on both sides and weakening the authority assumption.
  The rule handles wiring, loops and choice. Cell conservation, quota
  replay and the absence of undeclared quota events all use this rule.
* [`Shape.cutAt`](../Lorenz/Cut.lean) selects one occurrence in an
  observer's history. It splits the underlying sequence of primitive
  operations immediately before and after that occurrence. Every
  observer projects from this same sequence. This matters when the
  public log hides an operation, or when two payments look identical.

At a cut, let `P` be the preceding log. The following identity holds
for each name, including on a hypothetical path with too little memory.

```text
initial + grants(P) = primitive input + held aside + spent(P) + returned(P)
```

The prefix also passes the gate-by-gate quota replay. When the storage
peak fits, a second equation holds at that very operation.

```text
initial occupied cells + initial free cells
  = input cells + cells held aside + current free cells
```

See the [two-payment test](../tests/Cut.lean). It uses both a public
observer and an observer that can see a temporary allocation. The
[quota](../Lorenz/Balance.lean) and [buffer](../Lorenz/Footprint.lean)
bounds use the same cut. The detailed history is a proof device.
The executable continues to record only what its chosen observer sees.

## What must the caller have available?

An operation needs `a` units and immediately gives back `b`. Describe
that gate by the pair `(a, a−b)`. The first field is the smallest entry
balance that can fund it. The second is the signed net debit. If
`x = (p,d)` and `y = (q,e)`, composition and a common upper bound are

```text
x then y  = (max(p, d+q), d+e)
x join y  = (max(p, q),   max(d, e))
```

These [operations](../Lorenz/Resource.lean) are monotone in both fields.
Sequential composition is associative. The identity on valid pairs
`d ≤ p` is `(0,0)`. To see why the maximum is necessary, an initial
balance `r` must satisfy both `r ≥ p` and `r−d ≥ q`. A grant of five
followed by the return of four has peak five and net one. An initial
balance of one cannot fund that history.

What entry balance will leave `r` available when control returns?
The [backwards calculation](../Lorenz/Residual.lean) is

```text
required((p,d), r) = max(p, d+r)
required(x then y, r) = required(x, required(y, r))
required(x join y, r) = max(required(x, r), required(y, r))
```

This calculation agrees exactly with replay, including for a gate
that frees resources. It also gives a test for replacement. At the old
minimum entry balance, require the entire balance the old run left.
If the replacement can do this, it can fund every continuation the
old demand could fund. Conversely, failure gives a distinguishing
continuation consisting of just one gate for that balance. This is
an exact test on two **fixed demands**. The result and the path need
their own justification when choosing which demands to compare.

The same algebra applies componentwise to steps, cells and frames.
A call adds one dispatch step and one active frame during its body.
A resize needs the new block while the old one is still live. A refusal
can return prepaid work. A single final debit cannot describe those
temporary requirements. Named quota movements use separate projections
of the same algebra for the caller and the program.

There is one catch. Free storage affects control flow. Run `p` on
input `x` with `s` free cells to obtain a value and a usage record.
When composing, run the next command with the remaining free cells.
The reference interpreter can compute a hypothetical demand even
when the caller lacks the peak. [Admission](../Lorenz/Admission.lean)
requires every peak to fit. This explains how a larger storage grant
can select a more expensive path. Price composition on a fixed path
does not imply monotone behavior across paths. [Exact funding](Funding.md)
shows how to check every path selected by a larger memory grant.

### When the reserve depends on the result

Fix a nonempty finite list of possible paths. Each path gives the
caller an observation `o` and has a valid demand `(p,d)` for one resource.
Observations may repeat. A caller chooses a nonnegative integer reserve
`k(o)` for what it will do next. One initial balance must cover every
path. Assume changing that balance does not change the list.

Let `P` be the largest peak and `D(o)` the largest signed debit among
paths returning `o`. Then the least common balance is

```text
max(P, max over possible o of (D(o) + k(o)))
```

Each path imposes two inequalities. The balance must cover its peak,
and subtracting its debit must leave its reserve. Taking their maximum
gives the formula. [`requiredFor_iff`](../Lorenz/OutcomeDemand.lean)
proves the equivalence, including when a path frees resources.

**Which replacements preserve every such caller's budget?** The
[necessary and sufficient conditions](../Lorenz/OutcomeDemand.lean)
are that the common peak does not rise, every new observation was
already possible, and the worst debit for each retained observation
does not rise. Different old paths may witness the peak and the debit.

A caller reserving zero detects an increased peak. Otherwise, suppose
a new path returns `o` with debit `d` and no old path returning `o`
charged that much. Reserve `P + 1 − d` after `o` and zero elsewhere,
where `P` is the old peak. Every old path fits `P`. The new path needs
at least `P + 1`. This argument also detects an entirely new observation.
Dropping an outcome can preserve funding while violating a delivery
promise. The theorem compares budgets only.

For [the worker](Purchase.md), delivery costs 21 steps, refusal peaks
at 19 and spends seven. A 14-step backup on refusal therefore fits 21.
Swapping the two net debits while keeping the same maximum peak and
maximum debit would require 35. Conversely, raising just the refusal
peak to 21 leaves **every** common price unchanged. Once the caller
knows that only refusal is possible, the two prices at zero reserve
differ. The [Lean example](../Proofs/WorkerFunding.lean) connects the
original paths to the worker and tests both changes as hypothetical
alternatives.

### Where does physical distance enter?

The same calculation has a [timing interpretation](../Lorenz/Timing.lean).
For nonnegative delay `d`, `max(p, start+d)` describes a result ready
after `d` ticks of work and no earlier than absolute time `p`. A wait for
two results takes the later time. Chronological sequencing composes
these functions in reverse demand order. Given a deadline, `latest`
recovers the last possible start, or reports that even starting at zero
is too late. The [tests](../tests/Timing.lean) include an absolute
release time before and after a four-tick delay.

In one hypothetical profile the request travels to a site and back,
paying a delay per hop and a fixed service time. The placement comes
from the profile. A pointer, an amount of storage and a Lorenz step
count supply no physical distance or time by themselves. This model
does not change source admission.

## What did the caller get?

[What does a caller buy?](Purchase.md) follows the same worker through
success and refusal and asks how much of the grant can fund a fallback.

The [paired provider](../examples/quotas/pair.lorlib) advertises a
result of type `Worker | (Worker | Worker)`. Let `k` be its actual
payment, `c` the initial credit, `r` the initial spare positions,
`L` the original log and `x,y` the two arguments. Its
[public theorem](../Proofs/SendPair.lean) includes

```text
min(2,c,r) ≤ k ≤ min(2,c)
remaining credit + k = c
returned log = L ++ take(k, [x,y])
```

Conservation gives the second line but cannot imply the third. A
provider could spend one and write the wrong word. Sequence equality
rules that out. It still allows an idle provider unless the contract
also requires progress. With one credit and one spare slot, excluding
the zero-delivery exit and the two-delivery exit forces exactly one
payment and the first word. With two credits and just one spare slot,
a successful resize can deliver the second word too.

## Which promises survive replacement?

Let `P[E]` be a client linked with conforming providers `E`. A
portable result quantifies over all such environments. A linked
goal selects one. Write `H(P,g,s)` for [admission plus the required
observations](../Lorenz/Verify.lean) at storage size `s`, with step and
frame limits included in `g`.

```text
portable result     for every E and every s ≥ C, H(P[E], public goal, s)
linked delivery     for the chosen E and every s ≥ C, H(P[E], full goal, s)
least threshold     the smallest C satisfying the linked statement, if any
```

A returned sequence and the entire trace are different observations.
A provider could return the right log and drop another array internally.
The projection `publications(P[E],s)` retains only events created by
`publish`. Every conforming procedure is checked to have no such effect.
The observation therefore composes by concatenation across a call even
when that call releases private storage. A full public claim is an
equality, including length and order. For the [receipts
example](../examples/quotas/results.lor), it is
`publications(P[E],s) = [[17],[23]]`.

The linked goal can check every drop. Use `--suffix` to
require a final sequence of whole arrays. For the two-message example
the [source certificate](../Proofs/SendPair.lean) proves the following
result for every replacement and every `s ≥ 16`. Admission needs at
most 53 steps and two frames. The debit is two calls. There exists
a list `X` of earlier releases such that

```text
drops(P[E],s) = X ++ [[17,23]]
```

The selected implementations must also satisfy the header, which
requires `X = []`. The length of an array and the content of a repeated
block are independent facts. For example, if `data = [17]ᵏ` for some
`k` and `length(data) = 2` then `data = [17,17]`. The
[output check](Verification.md#portable-releases) can use both facts
even when the loop count is much greater than `k`.

A [complete storage profile](../Lorenz/Profile.lean)
can prove a least threshold or establish that none works. Exhausting
a checker limit yields an inconclusive result.

Try the three views of the same client after `lake build`.

```sh
lorenz=.lake/build/bin/lorenz
"$lorenz" portable examples/quotas/pair.lor --allow Calls=2 --suffix 17,23 --spends Calls=2
"$lorenz" explore examples/quotas/pair.lor 0
"$lorenz" require examples/quotas/pair.lor 46 2 --drops 17,23 --spends Calls=2
```

The public price is 53 steps, 16 cells and two frames. The linked
minimum at 46 steps and two frames is five cells. The
[study](../experiments/quotas/REPORT.md#what-did-a-payment-buy)
tests which clauses matter by weakening them one at a time. All
quantities here are abstract Lorenz resources. The model has no host clock,
external payment service or concurrent scheduler.
