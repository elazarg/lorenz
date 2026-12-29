# What can a delegated budget guarantee?

*29 December 2026. Baseline Lorenz at `f4a1db4`. [Plan and follow-ups](PLAN.md) ·
[Language survey](SURVEY.md) · [Using quotas](../../docs/Quotas.md)*

A caller with five units gives two to a procedure. The procedure can
spend at most two, even under substitution. Predicting that it will spend
**one** needs a stronger contract. Predicting what the caller will get
for that unit needs a statement about the result. We tested all three
questions and a fourth one about who controls the initial five.

The experiments below used one implementer. The reference models were
written separately from the interpreter, by the same author. We retained
negative controls and followed surprising results with new predictions.
The Lean proofs quantify over the abstract machine. The examples exercise
the parser, elaborator, executable checks, provider selection and messages
seen by a caller. No timing, usability or cross-language performance
comparison follows from them.

## Results at a glance

| Question | Evidence |
| --- | --- |
| Can an idle or replaced worker exceed its delegated amount? | [Conservation by name](#a-linear-counter-was-insufficient) bounds every prefix. [Caller limits](#closing-the-outer-boundary) bound grants independently of the source. |
| Does that ensure delivery? | An idle provider can meet a price. A [message worker](../../Proofs/Worker.lean) needs a progress law. [Stock assembly](#all-or-nothing-stock-assembly) follows from public clauses and conservation. |
| Can a caller predict the bill without knowing storage? | [504 ranges](#which-intervals-really-vary) matched the endpoints computed from 793 storage intervals in the generated sample. [Public contracts](#composing-offsets) can still lose precision. |
| Can two independent providers compose? | [Receipts](#two-providers-and-a-complete-source-proof) combines three quotas, 1,168 linked client checks and a proof from the source texts. |
| Can a payment imply a correct message? | [The two-message wrapper](#what-did-a-payment-buy) fixes the exact prefix delivered. The public session proof allows changes of provider between attempts. |
| Can we check the final data under replacement? | The [release analysis](#which-releases-survive-replacement) proved all 644 fixed receipts. It left the full result unproved in all 524 cases with a variable payment. |
| What can be replayed? | [Commands, coverage and limitations](#reproduction-and-scope) include the independent models, earlier programs and proof audit. |

## A linear counter was insufficient

We tried the smallest change first. Use an ordinary saved word as the
budget. A worker that preserves the word and one that assigns 100 to it
pass the same public price comparison. Starting from 2, the replacement
returned 100. The client can observe the inflation in a dropped array,
within 11 steps, three cells and one frame. See `contracts` in
[quotas.py](../../tests/quotas.py). Exclusive ownership of the cell says
who may change its contents. We also needed a law about the change.

We added `quota(T)`, a linear owner with a natural balance and a name in
its type. A pool grants and recovers it. Application code can split, merge
and spend. Existing pairs, choices, procedures, sealed representations
and resumable jobs carry it. A conditional split expands to split,
match and unpack. A shortage leaves the original owner intact.

For one name `t`, sum the balances of all live owners of that type.
Let `B` be this sum and `D` the sum of spend events. The procedure law is

```text
B(input, t) = B(output, t) + D(history, t).
```

The induction for [`Shape.accounts`](../../Lorenz/Accounts.lean) also accounts
for grants and returns. It composes by cancelling the intermediate balance
at each sequence boundary. The inactive alternative of a choice holds
nothing. For a provider, the proof that its body is internal excludes
grants and returns through loops, branches and calls. For a whole pool,
the equation specializes to `grant = spent + returned` for every name.
It holds even on the mathematical path of an underfunded run. Execution
still requires admission.

### Executable checks

| Control | Prediction and result |
| --- | --- |
| Two nested requests, balance 0–3, each request 0–4, inner spend or merge | 200 cases. The predicted trace and charge matched both spellings. |
| Edge balances and requests near the largest word | Four more cases. Equality succeeds, shortage by one preserves the balance, zero creates a real temporary owner. |
| Six requests across three names, nested up to three levels below each root | 64 generated programs with seed `20261229`. Exact traces for both spellings agreed with the model. |
| One step or one cell below the predicted minimum | Both denials checked on the conditional spelling of every case. `require` recovered the peak and `verify` confirmed the debits. |
| Cross-name merge, missing owner, second spend, fabricated grant, usage in a dead branch | The frontend rejected each. Both branches are checked even if one is unreachable. |
| 32-bit arithmetic | [The arithmetic law](../../tests/laws.py) checks the same 39 word cases as the scalar suite, including wraparound before a split. Each expected portable debit is paired with an incorrect one. |

The [reference model](../../tests/quotas.py) tracks only integers,
a live-cell count and a list of events. Its 268 request programs give
536 trace comparisons. A literal request costs two steps on shortage
and four on success including closing the share. A successful split
temporarily increases the number of live cells by one. Denial for that
cell cannot be used to select the shortage arm.

### Can syntax change the result?

The trace comparisons suggested a law that needed a careful boundary.
At zero free cells, first allocate a temporary empty array, release it
and request a slot in a separate array. Ignoring admission, the release
after a saturated subtraction leaves a free cell. The last request
succeeds. Grouping the temporary allocation and release into a single
prefix gives a net change of zero. The request then fails. Both programs
are denied at the first gate. The [test](../../tests/Imports.lean)
checks the two histories and equality of admitted observations.

We proved [reassociation, identities and substitution](../../Lorenz/TraceLaws.lean)
for the observation that gives the return value, entire charge and
ordered events when admitted, and no result on denial. With this
observation, the [conditional split](../../Lorenz/Quota.lean) has the same
semantics as the split, match and success-arm unpack it abbreviates.
This holds for arbitrary continuations, provider bindings, arguments
and budgets. The proof starts at the elaborated commands. It makes no
claim of identical source limits or identical checker diagnostics.

### Can a reservation and a quota share a branch?

A [five-attempt procedure](../../examples/quotas/charge.lor) set aside a
fee, then spent it on a successful write and merged it on refusal.
`issue` and `match` accepted the procedure. The original `reserve`
required both arms to restore **every** incoming owner, so it also
required the fee to survive. We kept the requirement that the named
target return as an array and used the ordinary branch rule for all
other owners.

[Scoped requests](../../Lorenz/Request.lean) now elaborate through dynamic
issue and match. [`Choice.after_trace`](../../Lorenz/Variant.lean) proves
the equality of admitted observations. The literal shortcut for
`issue` still saves the step of evaluating a width. We used identical
word parameters to compare the four combinations of split and request
syntax in [`scoped_requests`](../../tests/quotas.py).

| Cells | Words | Paid | Steps |
| --- | --- | ---: | ---: |
| 0–2 | Denied | — | — |
| 3 | `[]` | 0 | 54 |
| 4–5 | `[2]` | 1 | 56 |
| 6–8 | `[2,1]` | 2 | 59 |
| 9 or more | `[2,1,0]` | 3 | 53 |

All four profiles matched the predictions. The event sequences agreed
at the first size of each funded interval. Negative controls covered
an unclosed ticket, loss of the array in both arms and an omitted
refund inside an unreachable branch. In a separate control both arms
created a saved word. Three cells funded a refusal plus that word.
Four cells bought a reservation without leaving room to save the word.
Five funded both. This is why a successful run at one size gives
incomplete evidence of admission at every larger size.

## Can an interface determine the payment?

No price alone sufficed. The [client](../../examples/quotas/delegate.lor)
gave two of five calls to a procedure. We used providers that returned
two, one or zero units. The same public bound of 11 steps, three cells
and one frame for the client covered all three. All dropped the same
empty list of arrays. The [idle provider](../../examples/quotas/idle.lorlib)
passed the price check and failed the client's payment promise on relink.
[Imports.lean](../../tests/Imports.lean) also changes the environment
under the very same compiled client.

We then predicted spending from the balance coming back. On each
symbolic exit, if `L ≤ returned ≤ U` and the grant is `G`, the debit lies
in `[G − U, G − L]` with subtraction truncated at zero. Take the interval
covering all exits. Public clauses constrain calls. A provider's private
implementation cannot sharpen its public promise.

| Public balance law on a two-unit input | Predicted and observed portable interval |
| --- | --- |
| None | 0–2 |
| Return at least the input minus one | 0–1 |
| Return at most the input minus one | 1–2 |
| Return exactly the input minus one | 1 |

[`Enclosed.range_sound`](../../Lorenz/QuotaBounds.lean) covers every typed
binding and input storage size. [`Parsed.portable_goal`](../../Lorenz/QuotaNames.lean)
turns portable admission and selected debit bounds into the linked
verifier's goal at all larger sizes. A wide interval does not imply the
endpoints are feasible. A claim of exact spending fails if the interval
does not prove it.

### Where the analysis lost information

* A one-unit charge was initially hard to prove at zero. A refused
  split establishes that the balance is smaller than the request.
  Recording this [refusal fact](../../Lorenz/Partition.lean) proved the zero
  case and let a wrapper rely on the public guard.
* Splitting off an unknown word and putting it back lost the relation
  between the parts. A [symbolic difference](../../Lorenz/Partition.lean)
  retains the original total and the debit. Merging an equal amount
  restores the total in either order. Spending from the share before
  merging invalidates that argument.
* [Division](../../examples/quotas/divide.lor) leaves three calls and
  requests `3 * 4` bytes from ten. The initial portable estimate allowed
  zero to ten bytes of spending. [Word propagation](../../Lorenz/WordFlow.lean)
  now proves the refusal and the exact result of zero. The concrete run
  drops `[10,3]` at 26 steps, six cells and one frame. Its portable bill
  is 30 steps, eleven cells and one frame.
* A depth cutoff proved a balanced sum of 32 terms, yet lost a
  left-associated sum at seven terms. We kept the maximum of 63 nodes
  and charged per node visited. We tested both shapes at lengths 1–40
  in `word_budget`. Both prove a sum of one and zeros through 32 terms.
  At 33 terms the analyzer returns `Fuel=0..5` and the linked check
  still proves a debit of one. A `select` can determine the payment
  even if the unused value comes from an opaque helper. Both values
  are evaluated and paid for in the actual run.

## Two applications

### Retry a message without paying twice

The [worker](../../examples/quotas/worker.lorlib) holds an outbox and a
quota. It sets one call aside while requesting room for a word. A
refusal merges the share back. The [caller](../../examples/quotas/retry.lor)
can release a cached array, try again, send another message and cancel.
It recovers the unspent calls and a reusable slot.

| Cells available | Draw | Dropped arrays | Spending |
| --- | ---: | --- | --- |
| 0–7 | Denied | Mandatory storage needs eight cells | — |
| 8 | 47 | `[99]` and `[17]` | Calls 1, Slots 0 |
| 9 and above | 42 | `[99]` and `[17,23]` | Calls 2, Slots 0 |

The [worker model](../../tests/quotas.py) varied call grants 0–3, slot
grants 0–1, delegation requests 0–3 and eight storage sizes from 4 to 256.
It matched 192 exact funded traces and 64 denials. Giving the worker
more steps at eight cells cannot guarantee exactly one payment across
larger pools. There is no such minimum. The draw of 42 with both messages needs nine
cells. The portable estimate of 59 steps, 20 cells and one frame guarantees
admission across changes. The contracts prove zero slot spending and an
interval of zero to two calls.

Initially, the checker could print an interval but only accept an exact
request. Neither exact call count covered both admitted paths. We made
the same interval usable as a promise. With 47 steps, `Calls=1..2,Slots=0`
has a least sufficient storage of eight cells. The portable check proves
`Calls=0..2,Slots=0` and rejects the stronger lower bound of one. We
tested all ten inclusive intervals with endpoints in 0–3 against the
portable result and both linked thresholds. A relink to the idle
provider passes the range 0–1 for the delegation example and fails 1–2.

The [worker law](../../Proofs/Worker.lean) proves more for the chosen
implementation. At entry with `s` free cells, the message is appended
and one unit paid exactly when there is credit and the buffer's
one-word requirement is at most `s − 1`. The live share occupies the
remaining cell. On refusal the original job returns, including its
capacity. A replacement needs the stronger law for that conclusion.

### All-or-nothing stock assembly

A kit requires one board and two chips. Progress depends on **both**
conditions. With just individual guards, the checker rejected the
conjunction's syntax. Omitting the progress promise widened the portable
intervals to 0–2 boards and 0–4 chips. Two separate success clauses
overpromised. Either condition alone would have forced success.

We added conjunctions of public conditions. The same rule applies to
credit and free room in the worker. A [stock procedure](../../examples/stock/stock.lorlib)
now promises success when both ingredients are present, explicit refusal
when either is short, and balance equalities for both arms.
[`Stock.atomic`](../../Proofs/Stock.lean) uses the public clauses and
conservation alone to derive the exact pair of payments for every
provider. This is a property at call boundaries. It does not say that
two consecutive events form a single hardware transaction.

Four attempts with three boards and five chips give two successes and
two refusals. The dropped array `[1,1,0,0,1,1]` ends with the remaining
stock. Both orders spend two boards and four chips. The
[hand calculation](../../docs/Portable.md#price-a-production-line) gives
a portable bill of 78 steps, 21 cells and one frame. Both concrete
implementations need 15 cells. Checking boards first needs 67 steps.
[Checking chips first](../../examples/stock/chips-first.lorlib) needs 59.

[stock.py](../../tests/stock.py) tested 120 combinations of 0–5 boards,
0–9 chips and both orders. Let `k = min(4, boards, floor(chips/2))`.
Every result, debit and step count matched the following prediction.

```text
work = 35 + 9k + (4 − k) × shortage
shortage = 3 if the first ingredient runs out, otherwise 7
```

Weakening either threshold independently broke the wrapper. Reordering
conditions preserved compatibility. Spending a board after being refused
chips failed the declared recovery law.

## Closing the outer boundary

**Changing the grant.** Increasing the grant from five to six left the
payment and drops unchanged. Both clients passed their headers and
`compare` reported agreement. An author supplying the entire pool could
ask for more authority. We added `--allow Calls=5` as an independent
ceiling on the amounts a runner will supply. The altered client fails
before execution. The [controls](../../tests/quotas.py) cover all ten
pool commands, unknown names, extra permitted names, the empty list,
zero and maximum amounts, both sides of a comparison and a replacement
that spends nothing. [`Parsed.within_limits`](../../Lorenz/GrantLimit.lean)
bounds the grant and the sum of spending and returns on every prefix of
a run, including after substitution.

**Inventing a name at zero.** The initial balance invariant admitted a
handwritten Lean edit from a saved word to an arbitrary zero-balance
quota. Both occupied one cell, held zero credits and had zero units of
every resource. No positive units could be minted, but a zero payment
could put an undeclared name on the receipt. We strengthened pure edits
to preserve the count of owners per name as well as the balance.
[Imports.lean](../../tests/Imports.lean) now proves this construction
impossible for every name. [`Enclosed.report_lookup` and
`Parsed.authorized`](../../Lorenz/QuotaNames.lean) prove exact correspondence
between reported and declared names, and authorization of every movement
under a supplied allowance. Simply ignoring zero payments would have
hidden the error and confused an unused grant with an absent one.

## Testing the order of transfers

A total alone accepts impossible histories. If one unit is spent before
the initial grant of five and four are returned, the final equality
holds. So does a trace that tries to split five after one has already
been spent. The existing [demand algebra](../../Lorenz/Resource.lean) rejected
both rearrangements. It composes requirements by the following rule,
where the net change is signed and the initial balance is nonnegative.

```text
peak(x then y) = max(peak(x), net(x) + peak(y))
net(x then y)  = net(x) + net(y)
```

We gave every movement [two interpretations](../../Lorenz/QuotaDemand.lean).
An internal split of two needs two available but has zero net cost.
A payment of two needs two and uses both. An internal shortage requires
the observed available balance, equal to request minus shortfall.
[`Signature.Implementation.replay`](../../Lorenz/Accounts.lean) funds every
such gate from procedure inputs. The original conservation equation is
now a consequence of replay.

For the caller, issuing the grant of five needs five units. Settlement
returns four, so peak is five and net is one. With nine available, an
unchanged caller retains the four units outside the pool and recovers
four from it. [`Parsed.allowance_iff`](../../Lorenz/GrantLimit.lean) proves
that every declared name must be authorized and every caller replay
must be funded, in both directions. `funding` now reports the peak, net
and amount returned for each grant. The request model checks all three
on the same 268 programs. Passing an aggregate replay on its own would
not establish the ownership of individual shares.

## What makes two receipts equal?

`compare` observes ordered array data and total debits for the set of
granted names. It disregards the size of each initial grant, timing and
subdivision of payments. We varied four names across all 24 declaration
orders, increased the unused funds and divided charges into one-unit
payments. Each pair compared equal. One additional unit spent under
one name exposed a difference in each of the same 24 orders.
[`Parsed.compare_iff`](../../Lorenz/QuotaNames.lean) gives both directions
of this characterization over completed storage profiles. Preserving
the distinction between a missing name and a present zero was necessary
for that result.

## Can a slot be reused 4,096 times?

The first version of the checker could establish zero spending on 1,024
successive splits and merges of one slot. At 2,048 visits, dividing the
analysis allowance equally left too little for each visit. The inferred
spending interval became zero to five slots, and even the untouched
second grant widened to zero to nine calls. At 4,096 visits both price
calculations asked for 4,098 cells. The program ran in three.

We tested two independent rules. The first lets the checker stop applying
the [abstract transfer](../../Lorenz/Iteration.lean) when it reproduces its
input alternatives. A proof by induction on the remaining visit count
uses the transfer at *any* free-cell count. Concrete choices can still
change. The second uses storage conservation. Substitute the actual net
cell change into the [amortized net inequality](../../Lorenz/Interface.lean).
It suffices to bound the change in

```text
occupied cells + potential + logical size.
```

For a fixed representation without arrays this change is zero. Keep the full peak
inside the visit. Charge every visit for its work. We generalized the
proof required by a procedure bill to this inequality on executions.
The old structural estimate still proves it. The loop rule can use
the stronger deduction without exposing any provider body.

| Body, over 4,096 visits | Portable spending | Sufficient cells | Actual steps |
| --- | --- | ---: | ---: |
| Split and restore a slot | 0 slots, 0 calls | 3 | 20,484 |
| Try to spend one of nine calls | 0 slots, 9 calls | 3 | 12,310 |
| Restore a slot each time and pay once **after** the loop | 0 slots, 1 call | 3 | 20,488 |
| [Hold one slot, repeatedly invoke a public procedure](../../examples/quotas/lease.lor) | 0 slots, 9 calls | 4 | 16,410 |

**First revision failed for a procedure.** The initial invariant rule
worked at a known positive balance but lost every fact at an unknown
one. Here the first split must analyze both outcomes. A transfer given
its structural weight forgot the result. Twice that weight distinguished
the empty and nonempty cases, which were stable on the next visit.
We allowed one retry when a visit loses every fact, deducting both
attempts from the same 131,072 units. The procedure now proves exact
restoration for any starting amount. It accepts a one-cell public
price and rejects a zero-cell price. Spending the share instead of
restoring it fails the original balance clause.

**Partial invariants.** A grant of 4,294,967,295 calls keeps changing
throughout the loop. Linked verification proved 4,096 payments.
The portable checker conservatively retained the full interval. It also
forgot the five untouched slots. We gave the checker one last pass
from the facts common to the last two sets of alternatives, within the
same allowance. Every outcome of that pass has to preserve the facts.
The result was exact zero spending on slots, with a wide interval on
calls. In a control, 3,999 calls sufficed for all but the last of
4,000 visits. Only the shortage arm used a slot. The candidate invariant
failed, and linked verification established a debit of exactly one slot.

**Storage controls.** An array growing by eight
pushes still needed 13 cells. A choice with arms of unequal sizes
retained a positive possible net cost. In a loop that pays after each
successful reservation, two cells funded all refusals. Three funded
the first reservation but left no space for the mandatory share. Four
funded one payment and 26 funded all 16. See `long_loops` in the
[executable tests](../../tests/iteration.py).

## Paying a fixed fee until a balance runs out

A stable invariant preserved the untouched slots. It lost the payment
rate of one call per visit. To infer a [progression](../../Lorenz/Progression.lean),
the checker takes the first change as a hypothesis. For a two-unit fee,
it must derive a transition from `x + 2` to `x` for arbitrary natural
`x`. It uses a separate variable for each changing amount. The proof of
this rule uses the existing body transfer, including the public clauses
at a call. Both analysis passes come out of the original work allowance.

The first prototype required the entire loop to proceed at that rate.
For 4,096 visits it proved 4,096 payments out of 4,294,967,295, but
reported 0 to 4,095 out of 4,095. We limited each segment to the first
possible depletion, then analyzed the rest from the resulting amounts.

| Experiment | Portable spending after the change |
| --- | --- |
| 4,095 units, fee one, 4,096 visits | 4,095 |
| 8,191 units, fee two, 4,096 visits | 8,190 |
| 3,999 calls, spend a slot only if short, 4,000 visits | 3,999 calls, one slot |
| Two fees per visit, one call and two slots, 3,000 visits | 3,000 calls, 6,000 slots |
| Move a unit to another owner on each of 4,096 visits, then spend that owner | 4,096 out of 30,000 |
| [Free passes before paid credits](../../examples/quotas/priority.lor), 3,000 visits | 1,200 passes, 3,600 credits |

The [executable law](../../tests/laws.py) compared 4,096 attempts with
one aggregate debit for 37 grant and fee combinations, including zero
and the maximum word. For a positive fee, the independently calculated
total was `fee * min(4096, grant // fee)`. Each pair agreed on the
returned balance recorded in an array and the debit for every cell
allowance from three up. The portable checker also proved each debit.

[Controls](../../tests/iteration.py) included a guard on `c.balance + 2`
starting at the largest word. The guard becomes zero on the second
visit, after one payment. The other branch spent four slots. The
checker proved both totals. A guard that switched after 2,200 visits,
before exhaustion, defeated the original shortcut. The checker declined
to certify 2,400 payments. Linked verification found 2,200 and four slots.
The [later rule](#where-does-the-guard-change) proved both actual totals.
A provider with the weak price alone still allowed any spending up to
its grant. The same body with a published one-unit decrement proved
4,096 calls. The method is sufficient for some exact numeric patterns.
It can still lose precision on sequence changes and state-dependent
fees.

### Keeping unrelated observations

With 5,000 units, the progression initially proved an exact total of
4,096. Adding a live but unused array changed the estimate to 0–5,000.
The first implementation assumed the entire state was numeric. The
revised one keeps the original observations on one side of a product
and the fresh variables on the other. [`Mark.inFirst_iff`](../../Lorenz/Fact.lean)
covers every observation, including the origin of an array's contents.
All the retained facts must survive the symbolic visit. A control
consumed the only item of a queue. The checker proved one payment in
3,000 attempts instead of continuing to charge for the missing item.

We then tested a procedure taking an arbitrary quota and an audit array.
It borrows 5,000 if possible, pays a fixed fee for each visit and returns
the rest. It must preserve the audit sequence and pay at most the number
of visits. Two independent problems appeared.

* The empty tail of the input context had an abstract reference at
  entry and the value zero after a visit. [Both now use zero](../../Lorenz/Post/Shape.lean),
  the only possible observation for unit.
* A conditional split with two possible outcomes got enough analysis
  work for just one. Giving every small subterm twice its weight lost
  facts on an unrelated restoration test. A second attempt preserved
  both branches except at 985 visits, just below the work limit in
  that version. The final rule budgets for the two possible outcomes
  at [conditional split](../../Lorenz/Variant.lean) and at the start of
  [iteration](../../Lorenz/Iteration.lean). It replaces the earlier retry,
  which missed partial losses when one outcome survived.

The [regression cases](../../tests/iteration.py) cross both spellings of
the outer and inner split at 19 loop counts each. All 76 variants
preserved the array and proved the fee limit. An added write and a
limit one unit too small failed. The explicit inner form uses more
source operations, so its last case has 3,200 visits. The conditional
form reaches 4,096. These tests measure the precision of a bounded
checker. They do not assert that every equivalent source has the same
analysis cost.

## Does one uncertain resource make every payment uncertain?

We generated [252 schedules](schedules.py) with seed `251229`. Each has
two grants, an array initialized to `[7]`, and between 1 and 2,560 visits.
A separate Python model predicted both payments, both returns, all
dropped words and final capacity at one selected storage size per program.
All 252 comparisons agreed. A later check covered [every larger storage
allowance](#which-intervals-really-vary) from five cells. We checked that
each observed debit lay inside both portable estimates and that the second
interval was contained in the first. Both columns below use the final
revision. Each counts single-valued intervals out of 72 per row.

| Loop body | [Exit balances alone](Bounds.lean) | With the [authority check](../../Lorenz/Effects.lean) |
| --- | ---: | ---: |
| One fee | 72 | 72 |
| Two independent fees | 72 | 72 |
| Use the second grant on shortage | 72 | 72 |
| Select a fee by a wrapping word test | 72 | 72 |
| Pay after a successful append | 39 | 48 |
| Select a fee by removing an array entry | 72 | 72 |
| Reserve a share before trying to append | 24 | 46 |
| **All 504 estimates** | **423** | **454** |

In one case, 400 attempts to append and then pay could each spend one
call. The initial estimate allowed the entire grant of 450 calls and all
five slots. No payment or delegation of slots ever occurred. An induction
on the program rules out any such debit, even after the checker loses
track of the array. This initially recovered 55 exact zeros. The authority
check alone left the loose bound of 450 on the resource that *can* be
spent. The [payment rule](#what-if-each-payment-is-optional) later
tightened it to 400. In the final version the authority check accounts
for 31 additional exact zeros.

In the first replay those counts were 418 and 454. The [sequence
extension](#what-did-a-payment-buy) gives a constant fill a single
proved transfer, so the analyzer charges one unit of symbolic work
there. To isolate the difference we kept the new transfer and gave
`fillWord` its original `fill.flowWeight` in a separate build of
the exit-only control. That reproduced 418, with just the
write-before-payment row going back from 39 to 34. This is a change
in how much of the loop fits within the analysis allowance. Neither
the execution price nor the final 504 ranges changed.

At a procedure call we include every resource in its argument types,
even under a seal, a choice or a product. We used [two bodies](../../tests/iteration.py)
with the same interface, one idle and one that charged a slot held inside
all three constructs. Both failed the portable zero claim. The linked
checks established zero and one respectively.

### Can the second visit start a regular pattern?

The first run of the two columns gave 335 and 390. Removal accounted
for 38 missed results in each. The [cache](../../examples/quotas/cache.lor)
starts with one word. A successful pop costs two reads and each miss
costs a call. At 2,048 visits the linked run spent two reads and 2,047
calls. The first change to the cache prevented a proof of the rate on
the remaining visits.

We let the checker take one known successor when the first change
failed to fit a pattern, then look for a new pattern. This gave 428
exact amounts. A first version also retried when a pattern fit but
failed the symbolic check. It lost the last five payments in a test
that started with 195 calls and five slots. Repeated failed proofs
left too little work for ordinary iteration.

The next [rule](../../Lorenz/Progression.lean) stopped seeking a pattern
on the second kind of failure. The two versions were compared with
the earlier checker over three guards and 120 initial grants each,
from 5 to 1,195 in tens. The revised checker lost no precision on those
360 controls. The [regression tests](../../tests/iteration.py) include
three cases around the earlier failure.

### Charge storage where it grows

The cache's portable cell prices were 7, 22 and 2,054 for 1, 16 and
2,048 visits. Linked execution always needed five. We wanted the
bound to reflect the growth of the array, even when a replaceable
procedure did the removal.

We tried proving that total backing capacity plus potential can grow
by at most twice the published growth. A pure edit could turn two saved
words into an empty array with one spare cell. All previously required
totals agreed. The new [edit rule](../../Lorenz/Static.lean) preserves
capacity too. [The control](../../tests/Imports.lean) proves that edit
impossible. [Growth](../../Lorenz/Interface.lean) now includes the bound on
capacity plus potential. Primitives establish it, and procedure bills
require it of every replacement.

After adding logical length, a visit with growth `g` adds at most
`3*g` to the variable part of the charge. All three cache prices became
seven cells. The same bound held through a zero-growth procedure that
could pop an item or do nothing. An attempted replacement that pushed
a word failed its budget. The portable price of the stock line fell
from 29 to 21 cells, and the five-attempt write from 22 to 18. The
selected storage paths stayed the same.

### Initializing the queue with a loop

Four explicit pushes gave the correct payments but `repeat 4` lost
them. At 48 entries, even the explicit form lost them. We tried
doubling the weight of all loops. That widened four generated
estimates and broke a 16-visit regression. The revised
[iteration rule](../../Lorenz/Iteration.lean) divides the allowance evenly
when each live input can receive the body's weight. If that fails,
it tries to fund two alternatives up front.

We also extended the progression to changing array lengths and
changing lower bounds. This keeps a minimum on spare capacity after
the backing block grows. After 48 pushes and 48 removals the array
has 64 spare cells, though only 48 are guaranteed. A branch testing
the difference spends one call. The portable checker correctly
refused to prove zero.

The [tests](../../tests/iteration.py) cover 18 initial counts from
zero through 1,536 entries before 2,048 attempts. For the 14 counts
through 128 we also tried separate pushes. All 32 cases proved the
same payments as execution, including a second earlier cutoff at
eight entries. These changes also recovered two wrapping guard cases,
bringing the total to 430. At that stage, 74 intervals remained wide.
One execution per program cannot distinguish storage dependence from
a missed proof.

### Which intervals really vary?

We added a second comparison to [schedules.py](schedules.py). At five
cells even an initial payment fits, but an append must refuse. When
the log is full at capacity `k`, the next backing block costs `2*k`
and the old block remains live until copying finishes. The grants and
header cost three cells. So each new successful resize starts at
`3 + 3*k` cells, plus one if a fee is held during the request. Stop
after the last reachable write. Holding a fee can prevent a write
when the balance runs out. Paying after the write cannot.

The predicted endpoints, dropped words and both debits agreed with
`explore` on **793 intervals**, including the final unbounded interval
in each program. The outcomes split the 74 wide estimates into three
groups.

| Outcome across all sizes from five cells | Count |
| --- | ---: |
| Varies with storage when writing before payment | 24 |
| Varies with storage when setting aside the fee first | 26 |
| Constant despite a wide prediction | 24 |

Every missed constant involved a guard on `c.balance + 2`.

### Where does the guard change?

The old proof asked a guard to work for an unbounded residual balance.
That value could be larger than the original grant or the largest word.
We retained the checked first visit, bounded each independent variable
by the proposed segment and allowed an output to satisfy more than the
required facts. The range alone did little. [Word operations](../../Lorenz/WordFlow.lean)
also had to preserve it. For addition and subtraction, keep natural
bounds if the whole range fits. When every value wraps, translate both
endpoints by a word modulus. A range crossing the wrap can still lose
information. The changes recovered all 24 missed constants.

At 1,100 calls and five slots, `if c.balance` now supported a prediction
of 1,100 calls and five slots. The equivalent `c.balance > 0` and
`c.balance != 0` failed. We applied the interval test to the six
comparisons, conditional selection and negation. When a guard changed
partway through a proposed segment, trying half the length could
certify a shorter prefix. Every retained prefix must pass the full
symbolic test. The [guard experiment](guards.py) covered 360 original
cases and 369 threshold cases. The latter initially missed four in
which every subtraction wrapped. After the translation above, all
729 passed, as did 246 equivalent spellings. Both `portable` and
`verify` gave the predicted amounts on all 975.

### What if each payment is optional?

Recovering all constants gave 454 single-valued estimates. Only 480
of 504 intervals had **both** endpoints right. For example a grant of
801 can fund every one of 200 four-credit charges. Some or all of
the writes can fail. The possible debits include zero and 800.
Charging 801 is impossible with this implementation.

We used the [same progression](../../Lorenz/OptionalStep.lean) to count
payments. Prove that a visit either advances one payment or leaves
the selected amounts unchanged. When exhaustion could precede the last
visit, check that the residue cannot be spent by any remaining visit.
An observation from the first visit proposes a rate. Every check has
to succeed without assuming anything about the changing log.

This gave 492 tight ranges. A completely unknown exit already covered
all alternatives, yet carrying the other exits through the continuation
split the work between them. Keeping just the independently proved
bound in this case helped. Some first visits to a branching body also
had too little work to describe both exits. A bounded retry helped
there. All **504** intervals now have the observed extreme values.
This checks interval endpoints. A four-credit fee still cannot produce
every intermediate amount.

[Control programs](../../tests/iteration.py) spent six on refusal,
spent a normally untouched residue, or raised the last fee. All three
defeated the proposed upper bound. Replacing a one-unit promise with a
price alone also defeated it, despite identical linked execution.

We then ran [three follow-ups](fees.py) inside the original analysis
allowance. Each program in the first two groups also ran at both
storage extremes. The expected upper endpoint was
`fee * min(visits, grant // fee)` and the lower endpoint was zero.

| Programs | Initial tight | After revision |
| --- | ---: | ---: |
| 300 triples with both payment orders, seed `1331` | 549/600 | 600/600 |
| Empty log and a single grant, seed `42123` | 476/480 | 480/480 |
| Counts 225 through 530, two starting amounts and both orders | — | 1,224/1,224 |

Of the first 51 misses, 42 came from a write with an initially
unaffordable fee. The array changed each time but the balance was
invariant. We now try the shared facts as an invariant early in this
case. The other nine involved a fully unknown alternative. The four
misses in the next group retained the length while losing the balance
beside it. Checking for a lost field inside a product fixed those.
The consecutive sweep checked both sides of the transition in work
per visit. It tested the analytic formula against the checker.

### Public contracts for an unknown balance

The [inline log](../../examples/quotas/log.lor) has a known grant. Moving
it to a library lost the 800-credit limit. The analogous one- and
two-visit promises passed but ten visits already failed. We tried
projecting just one field, forgetting its neighbours and checking a
[per-visit law](../../Lorenz/Change.lean) under two conditions. For a proposed
debit `d`, the starting amount is either `x + d` or strictly below `d`.
Both upper and lower bounds must hold on every relevant exit of each
check. A failed attempt to grow the log can return the fee. A successful
one can spend it. Under either condition the debit lies between zero
and four. The extra probes are paid from the same allowance.

The combination of split and reservation has three possible outcomes.
In the first trial the checker lost all facts before proposing a rate.
With one incoming alternative, the retry now allows up to four times
the body's weight and pays for the original attempt as well. The
[provider](../../examples/quotas/record.lorlib) proves both balance bounds
and three array bounds, even with reversed input order. A wrapper
proved all five using just the public interface. Tightening any one of
the three nonzero offsets by a unit failed.

The [client](../../examples/quotas/batch.lor) spends zero to 800 credits.
At 387 cells and above it spends 800 for all 200 writes. We kept its
exact-payment variant as a [control](../../tests/iteration.py). An idle
replacement met the public interface and failed the linked exact claim.
A replacement charging on refusal met both at 603 cells and above.
At three cells it spent 800 on an empty log while the original refunded
every fee. Merely weakening the provider's promise to 801 broke
substitution, even with the original code.

We also mistook a successful `portable` report for proof of an exact
header payment in a test. The command accepts an explicit budget and
an optional payment request. Its budget defaults to the header while its
payment request defaults to reporting the inferred interval. We kept
these rules and added a separate verdict for header spending, with the
exact `--spends` argument needed to require it. A test checks a missing
name with an expected debit of zero, a weaker explicit request and a
stronger public promise.

### Composing offsets

The first change also lost ten previously provable exact lengths on
deterministic pushes. Checking weaker bounds on each visit wasted work.
We now prefer ordinary iteration on affordable deterministic visits
and test a tighter and a wider law on the same pair of probes. Both
are ordinary offsets `x - d + g` with subtraction saturating at zero.
The parser now accepts this combined form as well as the two individual
offsets. The [composition law](../../Lorenz/Change.lean) for repeating one
is exactly the existing `Demand.times` calculation. It concerns a
**bound** at every input. A run still has to fund each actual gate.

For a compulsory fee of four, the amount after 200 visits is at least
`x - 800` and at most `x - 803 + 3`. The latter is `max(x - 800, 3)`.
With 801 credits this admits payments from 798 to 800. Only 800 is
paid by the actual program. At 803 credits both bounds force 800.

[contracts.py](contracts.py) checked eight properties at 22 loop sizes,
from one to 2,560 visits. All 176 passed. A second test compared 30
batches with compositions of two separately checked procedures for fees
of 1, 2, 4, 19 and 65,537 over up to 4,096 attempts. For a fee `a`,
grant `x` and count `n`, the independently predicted portable interval
runs from `min(n*a, x-(a-1))` to `min(n*a, x)` using natural subtraction.
All 552 clients agreed with that prediction, 266 at a single amount
and 286 on a range. The linked charge matched
`a * min(n, x // a)` in each case. All 54 deliberately false promises
were rejected. A separate [executable law](../../tests/laws.py) composes
pop and push offsets across calls, including a second removal smaller
than, equal to and larger than the number just appended.

### What can a caller learn from a seal?

With two different implementations of `Box`, a thousand calls to
`task` had identical public listings and actual peaks of one cell.
The portable estimates were two and 1,001. The first type held a
saved word. The second could also contain a pair. Although both
implementations were idle, one contract permitted a change of size.

The [storage rule](../../Lorenz/Storage.lean) now computes a range of fixed
costs, excluding array backing. It holds the width of that range in
reserve once over the whole loop. Each visit still needs its temporary
peak. The proof uses the difference between the largest possible fixed
cost and the current one as credit. Even if a visit changes alternatives,
the occupied fixed cells plus that credit stay constant. The checker
keeps the cheaper of this price and ordinary repetition for each of
the peak and net change.

| Representation and body | Portable cells at 0, 1, 2, 1,000 visits | Linked peak at 1,000 | Linked steps |
| --- | --- | ---: | ---: |
| One word, idle | 1, 2, 2, 2 | 1 | 2,005 |
| One or two, idle | 1, 2, 3, 3 | 1 | 2,005 |
| Grow on first call, then use another temporary | 1, 2, 3, 3 | 3 | 5,005 |
| Alternate between one and two | 1, 2, 3, 3 | 2 | 3,505 |

The [three-cell client](../../tests/iteration.py) accepted both active
replacements for the second library. The one-word representation failed
compatibility. The optional `interface --resources` view exposes the
aggregate fixed range, whether arrays are possible, and all potential
quota names. The [interface law](../../tests/laws.py) checks that a
permutation of hidden fields leaves this view unchanged and still fails
the stricter layout check. [The public view proofs](../../Lorenz/Public.lean)
connect this information to the compiler's rules.

## Can a word represent a whole balance?

The grants are 32-bit words, transfers are natural numbers, and an
expression requesting an amount uses 32-bit arithmetic. A procedure
merging two shares could appear to cross the word boundary. We proved
three links in the argument against this possibility.

1. A [successful grant parse](../../Lorenz/Quota.lean) certifies distinct
   names, distinct local keys, at most 64 grants and one word per grant.
2. An [observer of primitive inputs](../../Lorenz/Balance.lean) records the
   types and values available at each edit, split, merge, payment and
   return. The total at an input cannot exceed the amount initially
   available plus grants. This includes the inputs to procedures after
   substitution. The observer exists for the proof alone.
3. Every individual balance in such a state therefore fits a word.
   For a visible quota the expression environment reads that exact
   balance, so requesting it succeeds with remainder zero.

At the largest grant, a [control](../../tests/quotas.py) split off
2³¹ units inside a procedure, sealed and reopened the owner and merged
it back. Requesting the balance plus one spent zero. Requesting the
balance then spent 4,294,967,295. Without a promise of restoration
the portable interval was zero to 4,294,967,295. Publishing the
unchanged balance with the same code narrowed it to a single value.

An application of a procedure in Lean can start from the natural
number 2³². The [counterexample](../../tests/Imports.lean) then reads
zero and leaves the original amount. An unconditional promise of zero
after a request for `q.balance` failed. The [dual construction](../../docs/Quotas.md#taking-the-whole-balance)
splits off zero, keeps this share and spends the remainder. It proved
the unconditional postcondition. The two programs agreed on spending
at every size from two cells up for six boundary grants.

## Two providers and a complete source proof

Can a caller predict one receipt per kit? The
[client](../../examples/stock/receipts.lor) starts with three boards, five
chips and four call credits. It prepares room by pushing and trimming
two words. Each successful assembly asks an independent worker to send
17. The [worksheet](../../docs/Portable.md#send-one-receipt-per-kit)
uses the prices from the two public listings. With `p` prepared positions
and `n` attempts, the prediction for these bills is

```text
steps = 12 + 10p + 22n
cells = 4 + 3p + (if n = 0 then 0 else 3(n-1) + 6)
frames = 1
```

Let `a` and `b` be the component prices. With `n` call credits,
`k = min(n, boards/a, chips/b)` kits are possible using integer division.
Given the published progress and recovery clauses, predict `ak` boards
and `bk` chips. Message delivery needs a separate argument.

| Public room guarantees | Predicted and checked call interval when `p = k = 2` |
| --- | --- |
| Nothing about the room transferred at start | 0–2 |
| Start transfers spare positions to the worker | 1–2 |
| A send also consumes at most one spare position | 2 |

The original pool needs at most 120 steps, 25 cells and one frame
through procedure replacement. The linked implementation needs just
85 steps and eight cells. [Controls](../../tests/stock.py) gave the
following results.

* With the initial contract, replacing the worker with one that writes
  zero left the entire public listing unchanged. It still paid twice.
  Relinking failed at 25 cells with `[0,0]` in place of `[17,17]`.
  The [next experiment](#what-did-a-payment-buy) kept this control
  and strengthened the published promise.
* Stopping and starting after each receipt costs two extra steps per
  kit. Without a guarantee on room at cancellation the interval widened
  to 1–2. Transferring spare positions back to the caller restored two.
* Increasing just the published prices changed the portable bill to
  152 steps, 41 cells and three frames. Reducing any one component by
  one was rejected. The linked result at 85 steps and eight cells
  remained unchanged.

### A charge can be compulsory while a second one varies

With 64 attempts, no preparation and 10,000 of each part, the first
analysis allowed the entire inventory. The public assembly contract
actually forces 64 boards and 128 chips. The first payment rule
allowed only two transitions, advancing all selected balances together
or keeping them all. The worker could refuse while the kit was still
consumed.

We [generalized the proof](../../Lorenz/OptionalStep.lean). When a mandatory
field advances with each visit, give an optional field a declining floor
and a fixed ceiling. Check the proposed transitions and the behavior
after exhaustion. With no mandatory debit the earlier payment index
still works. The same 64 attempts now give exactly 64 boards and
128 chips and a portable call range of 0–64.

A second failure appeared after the loop. Three distinct exits divided
the work for the remaining code into shares too small to retain facts.
[Sequencing and visits](../../Lorenz/Flow.lean) can now use a single range
when each remaining alternative would be underfunded. A first version
lost a tag before a match. A later one lost a symbolic input balance.
Both are now protected, as are sequence identities. A single range
can still represent a payment or a refusal. With a two-unit fee and
511 credits this distinction recovered the ceiling of 510. The segment
search also starts earlier to protect the last visits after a long
deterministic prefix. The analysis allowance stayed at 131,072.

In a diagnostic run of 594 checks, the first version missed 202
predictions and the mixed payment rule missed 40. The full series of
changes recovered all 594. This run repeated ten cases and paired a
different price with each assembly order. Those intermediate programs
are development observations. The [replay](receipts.py) removes the
duplicates and crosses both prices with **both** orders.

| Replay | Checks | Result |
| --- | ---: | --- |
| 292 inputs × two component price pairs × two assembly orders | 1,168 | All public bills and debit predictions matched. 644 fixed call counts, 524 ranges. |
| Linked verification of the same clients from the predicted cell count | 1,168 | All delivered exactly `k` copies of 17 and spent `ak`, `bk` and `k` units. |
| 880 more inputs near analysis boundaries × the same four providers | 3,520 | All portable predictions matched, including uncertainty starting on the last visit. |

For the full contracts the predicted call range is `min(k,p)..k`.
These bounds use what a client can infer from the clauses. The study
does not establish a witness for every lower endpoint. For example,
the original buffer can have more spare positions than the client
explicitly prepared.

### Which claims survive replacement?

[Worker.publicOutcome](../../Proofs/Worker.lean) uses the actual exported
clauses. Success costs one and increases the length by one. Refusal
costs zero, restores the original worker and requires empty credit or no
spare room. Initially, only the selected implementation's proof fixed
the appended word. The new public clause supplies that information too.
Both this proof and the stock proof read public clauses with
[`lorenz_clauses`](../../docs/Lean.md#read-the-public-clauses).

[Receipts.certified](../../Proofs/Receipts.lean) checks the three Lorenz
source texts together, including logical imports, against an independent
header and grant ceilings. Its portable conclusion covers admission,
all three payments and the final array `[17,17]` under any conforming
replacements. Its linked conclusion fixes the entire release history. `Receipts.minimum` proves that at 85
steps and one frame, delivery from every size at or above `n` is
equivalent to `8 ≤ n`. These are closed kernel checks. The theorem
starts at the chosen texts. It leaves filesystem selection outside
the claim.

We also changed only the client, in a separate clean build. Changing
the requested 17 to 23 left every declared ceiling and payment
unchanged. The portable payment check passed. The portable data check
rejected `[17,17]` and proved `[23,23]`. The linked checker found
`[23,23]` at 25 cells. Rebuilding `Proofs.Receipts` rejected both
source theorems. Restoring the file rebuilt both and passed the audit.
This control tests the build dependencies as well as the propositions.

## What did a payment buy?

A worker paid the correct fee and wrote the wrong message. We tried an
ordered suffix in its existing sequence equality.

```v
ensures job.left.sent == job.sent ++ [message]
ensures job.right.sent == job.sent
```

The original code proved both. Writing zero violated the first clause.
Promising a zero instead made that worker valid on its own and the
replacement check rejected it. Removing the success clause from both
contracts recovered the earlier behavior. These cases are in
[stock.py](../../tests/stock.py).

We then increased the startup bill on both sides by two steps and one
cell. A replacement allocated and dropped an empty array before packing
the worker. It passed the public checks, including the data promises.
The log was correct and both payments were correct. Relinking at
26 cells rejected `[[],[17,17]]`. A promise about the returned owner
leaves room for other observable events during the call.

### Following the exact words

The [first rule](../../Lorenz/Sequence.lean) keeps an input path and at most
64 additional terms. A parameter in a published suffix is replaced by
its actual argument only with a proof that this word is known exactly.
A constant fill uses the same transfer for every copy. The checker
tests the width before constructing a list. A zero-width fill preserves
the words even if the value is unknown.

This proved both appends in a two-call wrapper. A simple rollback
failed. The old trim rule discarded the entire sequence, even if only
a newly pushed word was removed. We changed trim and pop to consume the
last known term. Pop can also return that term as a numerical value.
This required a proof that the tracked value fits a 32-bit word.
Beyond the known suffix the checker forgets the exact contents.

The [two-stack model](sequences.py) enumerated 85 suffixes of length
zero through three over two input names, zero and the largest word.
With seed 291229 it also generated 160 programs mixing direct pushes,
calls, trims and transfers between two arrays. All 245 programs proved
both data and length clauses. All 245 linked checks matched the
prediction on distinct word inputs with nonempty initial arrays.
Changing a single term of one nonempty result at a time produced 379
rejections. Separate controls varied a fill over 14 widths from zero
to 4,096. A width above 64 lost the exact suffix and retained the
length. A [Lean control](../../tests/Measures.lean) used a symbolic
width of 4,294,967,295, beyond the named source limit.

### What can we promise with room for just one?

The [pair wrapper](../../examples/quotas/pair.lorlib) stops after a
refusal. Its tags record two, one or zero messages delivered. Our first
guards forced both messages with two slots and two credits, and neither
with no credit. With one credit and two slots they still allowed zero
to one. A dedicated guard for exactly one credit fixed that case.
It still gave `0..2` for one slot and two credits. Here the second
write can succeed or fail, so forcing either successful outcome would
be incorrect.

The new [exclusion](../../docs/Postconditions.md#excluding-an-exit)
forbids the no-delivery path when there is at least one credit and one
spare position. That also made the special one-credit guard unnecessary.
[SendPair.certified](../../Proofs/SendPair.lean) proves, for every
implementation meeting the wrapper's signature, that the number paid
lies in `min(2, credit, room)..min(2, credit)`. It equals the length
of the prefix appended from the two arguments. Excluding the two-word
result with at most one credit matters because natural subtraction
truncates at zero.

The [model](../../tests/quotas.py) crossed 0–3 prepared positions, five
grants and five message pairs, including equal, unequal and maximum
words. Predictions from the preparation count gave 65 fixed charges
and 35 ranges. At storage sizes zero through eight, all 410 admitted
traces and all 490 denials matched. No larger size is needed to
accommodate any resize in this grid. `require` matched all 100 least
thresholds for delivery of the full affordable prefix with the stated
step and frame allowances. The supplied [client](../../examples/quotas/pair.lor)
has a portable budget of 53 steps, 16 cells and two frames. It needs
46 steps, five cells and two frames with the selected providers.

[Worker.exchange_agrees](../../Proofs/Session.lean) covers arbitrary
finite lists of attempts, with a separate implementation and free-cell
count at each stage. It counts actual payments in the joined event
logs of starting, sending and cancelling. Each accepted word appears
in order after the original contents. A refusal preserves the whole
job. With one credit and one initial spare position per attempt,
`Worker.exchange_all` proves delivery of the entire list. These are
laws about the results of the individual Lorenz invocations. They leave
admission of the surrounding program to the usual budget check.

## Which releases survive replacement?

The private array and the wrong message exposed two different
questions. For an ordered list of arrays `Y`, the
[portable observation](../../docs/Quotas.md#which-drops-count)
`--suffix Y` asks for a proof of

```text
for every conforming environment E and every funded size s,
there exists a list X such that drops(client[E], s) = X ++ Y.
```

Here a funded size means at or above the portable cell budget.
`--drops` requires `X = []`. An earlier private release can be in `X`.
Earlier words inside the last array cannot. The [proof](../../Lorenz/Output.lean)
uses the same `Verify.Holds` as the linked observation.

The checker pairs the ordinary value with a [stack of releases](../../Lorenz/Releases.lean).
A procedure call erases knowledge of that stack. Public clauses still
describe the values that return. Releasing those values later can
prove a fresh suffix. The concrete history has no such truncation.
The analysis keeps the newest 64 releases. At exactly 64 drops our
first version lost the evidence that there were no earlier ones. The
[boundary test](../../tests/laws.py) now proves the full list there
and only the last 64 arrays at 65, 128 and 1,024 drops.

Both providers in the private-buffer experiment proved a final array
of `[17,17]`. Neither public interface sufficed for the entire list.
Only the quiet linked provider satisfied that stronger demand.
The weak contract allowing a zero in place of a message could still
prove the payments. It could not prove the suffix.

In the 100 [two-message clients](../../tests/quotas.py), the checker
proved the exact affordable prefix in all 65 cases with a fixed charge.
For the other 35, neither endpoint alone was guaranteed. The linked
minimum for a final array agreed with that for the complete list in
all 100. The selected providers release no private arrays. For the
245 [two-stack programs](sequences.py), the public checks proved the
last two arrays in order and the last one alone. They rejected reversal
and left the full list unproved across the private call.

### When more information weakens a proof

We first made every fresh buffer carry its exact empty sequence through
the ordinary payment analysis. Subsequent pushes grew literal lists,
interfering with the induction used for changing balances. In one case
with 256 attempts, three boards, five chips and no preparation, we lost
the exact two boards, four chips and zero to two calls. The result
allowed the entire grants of three, five and 256. The exit-only control
in the schedule experiment changed from 423 to 422 single-valued
ranges. The final count with the authority check remained 454.

We separated the optional release analysis from the payment analysis.
Each uses the same transfer and iteration rules with its own work
allowance. The ordinary control returned to 423 and all 504 final
ranges were tight. In the new pass we can recover an empty sequence
whenever the length is proved zero. This matters when a preparation
loop pushes hundreds of words and a second loop removes them.

Of 522 fixed receipts of at most 64 words, the first release check missed
88. We isolated 251 short, fixed clients with full worker contracts in
the boards-first order, across both tariffs. Recovering empty buffers
reduced the 44 misses to nine. A diagnostic run with twice the allowance
proved cases such as 640 attempts after preparing 320 positions, even
though those positions eventually contained just two receipts.
We kept the allowance at 131,072. If the proposed length progression
would exceed the literal limit, we allowed a separate length proof
and a weaker description of the contents. Each induction step must
imply the required facts. The remaining nine cases passed. Across
both orders all 522 predictions held. The 122 longer fixed results
and the 524 potentially variable ones remained unproved.

### Repeated data at a known length

A receipt log has the form `[17]ᵏ`. The loop count gives an upper bound
on `k`. What establishes its exact value? We tried an independent
[content invariant](../../Lorenz/Period.lean) and length proof. For a fixed
block `B`, a bounded tail `T` and a measured length `L`, the equations are

```text
data = Bᵏ ++ T
L = k × length(B) + length(T)
```

For a nonempty block they determine `k`. For an empty block the
result is simply `T`. The analysis proposes a block after observing
a visit and checks preservation at an arbitrary later visit before
skipping iterations. When individual visits are analyzed it also
checks whether a literal prefix can be compressed by expanding the
candidate and comparing all terms. A successful pop from a whole
number of blocks can expose a final block because success implies
positive length. A trim on a possibly empty sequence cannot assume one.

The first version proved 12 of 61 long receipts in the boards-first
order. The first write sometimes changed the known spare capacity.
One later proposal used `[17,17]` as a block when each visit added a
single 17. Choosing the shortest whole period of the observed words
recovered all 61. The [complete replay](receipts.py) then matched
every prediction.

| Publicly inferred calls | Clients | Final receipt proved | Matching full linked result |
| --- | ---: | ---: | ---: |
| Fixed, at most 64 | 522 | 522 | 522 |
| Fixed, more than 64 | 122 | 122 | 122 |
| Interval with distinct endpoints | 524 | 0 | 524 |

The third row concerns the sufficiency of these public facts. A failed
proof does not exhibit a replacement that violates the result. A fixed
bill alone does not prove a repeated word either. Here the worker
promises that each success appends exactly the requested word and that
refusal preserves the log.

The [sample-frame test](sequences.py) charges one tick for a frame of
one to 64 words. An initial inline transaction exceeded the limit on
local operations at 4,096 visits. A provider now checks the tick and
emits a frame, with a tag for shortage. A one-word frame uses a constant
in the procedure, avoiding the local cost of passing unused arguments.
Other frames substitute public parameters, including the largest
32-bit word. The four-word frame repeats a two-word pattern.

The first run of this version proved 67 of 70 clients. The remaining
three appended two unrelated markers after exactly 64 repeated words.
Checking the previous prefix alone and keeping the new tail separately
recovered all three. Both public and linked checks then agreed with
every predicted charge and sample. Of the 70 clients, 43 had more than
64 words and eight had 4,096. Both checks rejected all 130 mutations
of a word or the number of frames. The [executable laws](../../tests/laws.py)
also exercise a change after 81 writes, possible refusals, rollback
and the [observation limit](../../docs/Prices.md). A
[kernel check](../../tests/Proof.lean) accepts a 65-word result and
rejects a request for only 64 copies. A second kernel test checks
that a symbolic length of 4,294,967,295 cannot trigger reconstruction
of a repeated array.

## Compatibility and the meaning of a linked price

For the one-cell procedure, `price` initially printed a linked bound of
4,096 cells alongside the new public bound of one. Both were sufficient.
Taking the smaller proved bound for each component gave one on both
lines. [`Procedure.quote_fits`](../../Lorenz/Pool.lean) now guarantees the
linked estimate always fits the public bill.

The [baseline comparison](compat.py) extracted 80 files from `f4a1db4`.
For 388 queries, exit code and both output streams agreed byte for byte
with the baseline executable. This includes 367 successes and 21
rejections. A preliminary run with no budget on several headerless
traces compared help messages instead of traces. Those messages changed
to document the new options. The replay supplies explicit budgets to
exercise actual programs. This comparison does not cover all invalid
command forms or the Lean API.

We separately checked 296 procedure prices at input sizes 0, 1, 8 and
64. All public lines matched. In 17 cases the linked result tightened
to the predicted componentwise minimum. The other 279 were unchanged.

## Reproduction and scope

From the repository root, use the pinned toolchain.

```sh
lake build
lorenz=.lake/build/bin/lorenz
"$lorenz" portable examples/quotas/delegate.lor --allow Calls=5
"$lorenz" funding examples/quotas/delegate.lor --allow Calls=9
"$lorenz" portable examples/quotas/exact.lor --allow Calls=5 --spends Calls=1
"$lorenz" portable examples/quotas/lease.lor --allow Calls=9,Slots=1 --spends Calls=9,Slots=0
"$lorenz" portable examples/quotas/priority.lor --spends Passes=1200,Credits=3600
"$lorenz" portable examples/quotas/cache.lor --spends Calls=2047,Reads=2
"$lorenz" interface examples/stock/stock.lorlib --resources
"$lorenz" explore examples/quotas/retry.lor 0
"$lorenz" require examples/quotas/retry.lor 47 1 --spends Calls=1..2,Slots=0
"$lorenz" portable examples/stock/line.lor --allow Boards=3,Chips=5 --spends Boards=2,Chips=4
"$lorenz" relink examples/stock/line.lor examples/stock/stock.lorlib examples/stock/chips-first.lorlib
"$lorenz" portable examples/stock/receipts.lor --allow Boards=3,Chips=5,Calls=4 --suffix 17,17 --spends Boards=2,Chips=4,Calls=2
"$lorenz" require examples/stock/receipts.lor 85 1 --drops 17,17 --spends Boards=2,Chips=4,Calls=2
lake test
lake env lean tests/Audit.lean
python3 -B experiments/quotas/schedules.py
python3 -B experiments/quotas/guards.py
python3 -B experiments/quotas/fees.py
python3 -B experiments/quotas/contracts.py
python3 -B experiments/quotas/receipts.py
python3 -B experiments/quotas/sequences.py
(cd trials/01-observatory && python3 -B score/replay.py ../../.lake/build/bin/lorenz)
(cd trials/02-handoff && python3 -B score/replay.py ../../.lake/build/bin/lorenz)
```

The six experiment scripts listed above in `experiments/quotas` run separately from `lake test`.
To replay the new ownership and pricing tests in the main suite,
run `python3 -B tests/quotas.py`, `python3 -B tests/iteration.py`,
`python3 -B tests/stock.py`, `python3 -B tests/laws.py -k quotas`
and `python3 -B tests/laws.py -k 'release histories'`.
The full suite passed, including all 62 executable language laws.
The [audit](../../tests/Audit.lean) accepted 14,730 declarations in 156
modules. The two frozen trial replays passed 105 and 26 automatic checks
respectively. They exercise existing programs. Neither is a new test of
how a first-time author would use quotas.

For the baseline comparison use a full clone with the old commit.

```sh
baseline=$(mktemp -d)
git archive f4a1db4 | tar -x -C "$baseline"
(cd "$baseline" && lake build lorenz)
python3 -B experiments/quotas/compat.py "$baseline/.lake/build/bin/lorenz"
```

We also replayed the older [migration checks](../../tests/compare_legacy.sh)
against `704ef7f`. We used Lean 4.37.1 for both builds, overriding
the older snapshot's 4.37.0 pin. The comparison covered 264 codec calls,
32 pool configurations, 140 array pools and ten rejected sources. All
75 isolated fixed-length declarations were accepted. Only 17 of the 75 libraries
worked unmodified. This older comparison measures migration of selected
programs across language generations.

The quantities are Lorenz values. A payment is an event in a sequential
interpreter. There is no real billing service, persistent account,
clock, parallel scheduler or isolation from host resource consumption.
See the [verification map](../../docs/Verification.md#named-quotas)
for exactly what the proofs assume about parsing and execution.

## A prospective author experiment

The [two-channel sampler](../../trials/03-sampler/README.md) asks a
new author to work from the interface, the guides and a fixed allowance
of two different resources. The first submission includes both the
client and a hand calculation. The scorer tests two compatible providers
and a variant that charges the right fee but swaps the channels. It
also checks the public promise that this defect would have to weaken.

The designer's reference price of 109 steps, 42 cells and one frame
agreed with Lorenz. A later storage rule lowered the estimate to 30 cells,
and the exercise was [recalibrated](../../trials/03-sampler/README.md#predictions-and-controls). Both providers preserve the final array. Their complete
histories differ at every sufficiently large storage size. A
[Lean proof](../../trials/03-sampler/score/Calibration.lean) uses the
same compiled pool with two provider environments to show that no
complete release list is a public guarantee. The reference
and scorer controls calibrate the task. A later set of
[ten runs by one AI model](../../trials/03-sampler/runs/opus-5.6/RESULTS.md)
all passed. There is no result from a human author yet.
