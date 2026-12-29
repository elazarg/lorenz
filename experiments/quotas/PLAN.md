# Can a caller delegate a bound?

The baseline is Lorenz at `f4a1db4`. A saved word can encode a counter. This
experiment asks whether the *language* can guarantee an upper bound even
when a provider changes its code and the caller sees only a signature.

## Predictions and falsifiers

1. A linear word by itself suffices. Try inflating its value or exchanging
   two unrelated units in a replacement with the same public price.
2. Give each resource a name and track the sum of unspent units across
   all live owners. A callee with no other access can spend at most the
   amount passed, even after splitting, packaging, calling, cancellation
   or substitution. A hidden grant, double spend, mixed-unit merge or
   lost balance refutes this. Test the unused branch as well.
3. Every failed split costs work but preserves the entire balance and
   needs no new cell. A successful split holds one extra cell until
   consumed or merged. Check zero, equality, shortfall by one, the largest
   word, nested splits, repeated attempts and an intervening buffer
   reservation. Cross-check exact work, peak, events and outputs against
   an independent state machine. Test one unit below sufficient funding.
4. Conservation alone guarantees delivery. Replace a worker with one
   that uses its grant differently. Test both the library and the client
   promise across all larger cell allowances. Look for two providers with
   identical ordinary array observations and different resource use.
5. A published exact price and a guarded progress law survive wrapper
   calls. Weaken each separately and test the consumer.

## Evidence

Use Lean for universally quantified claims about the actual interpreter
and public contracts. For executable predictions use small exhaustive
domains, a fixed seed and hand-calculated cases. Keep failed predictions
and controls. Require the old suite, both frozen trial replays and the axiom
audit. These are design tests by the implementer. A fresh-author usability
study needs independent authors and frozen materials.

## Follow-up after the first replay

A passing price permitted a replacement that spent nothing. Can the
public value laws close that gap *before* linking? Predict these intervals
for all conforming providers, including providers we have never run.

| Pool | Predicted spending from the interface |
| --- | --- |
| Delegate 2 of 5 through the weak `process` contract | Calls between 0 and 2 |
| Same client, contract `ensures q.balance == q.balance - 1` | Calls exactly 1 |
| Same client, lower bound only | Calls between 0 and 1 |
| Resume, retry and cancel | Calls between 0 and 2, Slots exactly 0 |
| Reorder grants, add packaged returns or change the implementation within a contract | The same bound for each name |

Reconstruct spending by subtracting the **returned** balance interval
from the grant. Reuse the published transfer at each call. In particular
the actual implementation's private price and body cannot narrow the
interval. Seek a Lean proof for every abstract exit, then substitute
providers at both endpoints. Treat a wide interval as inconclusive about
an exact cost. Keep exact executable observations as a separate check.

## A second domain

Pack one board and two chips into a kit. If either component runs out,
both quantities must be restored. A provider must succeed whenever both
thresholds hold. A wrapper using only that promise must inherit the same
guarantee. With three boards and five chips, predict two successes,
a refusal with one of each left, and another identical refusal. No call
can spend a board without two chips. Check all small inventories and both
orders of checking stock. Try weakening either threshold independently.
The same form of guarantee should suffice for a message worker with both
credit and spare capacity. Avoid an assembly-specific primitive.

## Who chooses the initial grant?

The pool author chooses every initial amount. If an agent supplies the
whole pool, unchanged observed spending need not imply unchanged access.
Change a grant from 5 to 6 without changing a one-unit payment. Predict
that ordinary delivery checks still succeed. Give an independent caller
an explicit allowance of 5. It must reject the larger request even if
the code spends nothing. Changing the name or adding an unlisted zero
grant must also fail. An explicit empty allowance permits only a pool
with no grants. Check the same policy before tracing, checking and
substitution, with no partial output on denial.

## Can an empty owner be invented?

The caller can refuse even a grant of zero. Try a Lean primitive with a
saved word as input and a quota of an unrelated name and balance zero as
output. The first accounting rule preserved cells and balances alone.
It accepted this edit. Spending the fabricated owner would add an entry
to the receipt. Keep that construction as a negative control. Require a
proof that every reported name was declared, including at zero and across
substitution. Predict that preserving both the number of owners and their
units in pure edits will suffice. Splitting may create a new owner only
when the input already owns that resource.

## Does parenthesization limit ordinary arithmetic?

The six-level word analysis proved 39 arithmetic cases yet lost a sum of
eight constants. It could visit 63 nodes in a balanced tree. Compare
balanced and left-associated sums of one and zeros at all lengths 1–40.
Predict the old cutoff causes a difference at length 7. With a fixed
allowance of 63 expression nodes instead, both shapes should be exact
through 32 terms and conservatively unknown from 33. A helper should
remain opaque, even though an unused arm of a select need not be known
to compute the result. In all cases the linked charge must include every
executed operand, regardless of static precision.

## Can a single spending contract cover both retry paths?

At eight cells Lorenz spends one call. At nine or more it spends two.
The exact goal for one has no sufficient minimum and the exact goal
for two excludes the successful retry at eight. Predict that a closed
interval of 1–2 calls and exactly zero slots admits all sizes from eight
with a draw of 47. The public contracts permit 0–2 calls. Predict that
a portable check for 1–2 is inconclusive and one for 0–2 succeeds.
Check containment in both directions, empty and missing names, both
endpoints, an inverted range and an upper endpoint larger than the
largest word. An interval must never permit a missing name. Check the
same source goal again after substituting an idle provider.

## Can the same demand algebra explain quotas?

The conservation equation alone cannot distinguish a trace which spends
one before receiving a grant from one that receives it first. Predict
that Lorenz's existing gate replay suffices to reject this reorder. For each
name the program starts and ends at zero. A local split or merge needs
the transferred amount available but leaves the aggregate unchanged. A
shortage witnesses the balance actually available to that owner. The
caller needs the entire grant up front, receives the unspent part at the
end, and pays the spend as net cost. Test zero, full use, a transfer
greater than remaining funds, and extra headroom. Predict that the same
peak and net law holds for every storage size and every typed binding.
A replay of the aggregate does not establish individual ownership. Keep
the type check and the name check even when quantitative replay succeeds.

## Can an invariant survive a long loop?

A sequence of borrowing and returning the same slot inferred zero
spending at 1,024 visits. At 2,048 the estimate widened to all five
slots and all nine units of an untouched second resource. The analysis
divided work equally across visits, starving individual operations. Try
recognizing a fixed point of the abstract state. Predict exact spending
for 4,096 neutral visits and for a loop that spends each of nine calls
once then refuses. Test changes *after* the loop to catch false fixed
points. At a real reservation boundary a change of available storage may
still change the outcome. Check both arms. A loop that keeps changing
past the analysis allowance should return a conservative interval.
Keep the per-analysis limit of 131,072 units.

## Can a temporary owner be charged just once?

A neutral loop of 4,096 visits over two live grants needs three cells
at execution. Both separate and linked checking ask for 4,098. A
successful split adds one owner, a merge releases one, and a refusal
does neither. The price joins the maximum allocation to the minimum
release, accumulating one phantom owner per visit.

Predict a three-cell sufficient bound by using the storage conservation
law at a loop boundary with a fixed footprint. Keep the peak needed
inside the loop. Check that the same law is available inside a public
procedure and after substitution. As negative controls, use a loop that
retains a growing array and a choice whose arms have unequal sizes. A
constant number of names alone cannot justify reuse.

## Can the linked estimate exceed the public one?

After the loop repair, a procedure with a public one-cell price still
printed a linked estimate of 4,096 cells. Both inequalities hold, but
this obscures an available proof. Take the smaller of the two certified
bounds per resource. Predict equal or smaller linked prices on the old
library corpus with identical public output. Compare each exported
procedure on logical input sizes 0, 1, 8 and 64. Keep the original 388
comparisons and score these extra queries separately.

## Can an untouched balance survive when another keeps changing?

After adding the invariant rule, a long loop charging one of
4,294,967,295 calls at each visit still reported a possible loss of
five unused slots. A syntactically equal list of states is too strong
a requirement. Try a common pattern for the last two sets of states,
forgetting the observations that changed. Require a **new** pass from
the pattern to prove it is invariant. Leave enough of the existing
allowance for that pass. Predict zero spending on slots even when the
call estimate remains wide. For a falsifier, change slots only on the
final visit when calls run out. The analysis must allow that change
even if no earlier visit touched slots.

## Do the two spellings always agree?

The nested-request model compared 536 traces for the conditional and
expanded forms. Seek a proof about every continuation, including a
procedure changed after compilation. Require the same returned values,
usage and event sequence after admission and rejection at the same
budgets. A raw hypothetical run can continue with zero available cells
after a mandatory allocation has already exceeded its budget. Try
reassociating an allocation, release and reservation with no free cells
and check whether the raw traces agree. Prove reassociation at the
funded boundary, then apply it to the actual block constructors used
for split, match and unpack.

## Can every branch spend or return a temporary share?

Try setting aside one unit before reserving a write. On success pay
the unit and write the remaining balance. On refusal merge it back.
`issue` and `match` allow this, while `reserve` rejects the same pair
of continuations. The latter requires every incoming owner to remain
live, including the share that both arms have consumed.

Give both operations the ordinary rule for joining live owners. Keep
the extra requirement that `reserve` restore the named array. Predict
the same traces for all four combinations of conditional or explicit
split and scoped or explicit dynamic reservation. Use the same width
expression in both forms, since `issue` with a literal has a cheaper
specialization. Run a five-attempt procedure on three credits. Expect
no admission below three cells, then payments of zero at three, one at
four and five, two from six to eight, and three from nine up. Check that
both arms can create a common result, and reject a missing refund on
one path, an unclosed ticket, and loss of the named array on both paths.

## Can we prove a fixed rate without unrolling the loop?

The unchanged slot survived 4,096 payments, but a grant of
4,294,967,295 calls still gave the whole interval for possible payments.
The linked run used precisely 4,096. Try a rule for an arithmetic
progression on each numeric observation in a product. A single visit
can suggest how much each amount changes. Check both the initial values
and a second visit on **arbitrary** residual amounts. Only use the
prediction if all possible successors have the specified changes. Pay
for both probes out of the original analysis allowance.

Predict exact totals for one and two units per visit, two independent
charges with different rates and a procedure with a published debit.
Include the boundary where the last charge leaves zero. Refuse a
shortcut if any charge could run out early, if a hidden branch can
change behavior later, if a provider permits a smaller payment, or
if a wrapping word operation invalidates the natural progression.
The existing proofs for stable loops and the partial invariant must
still work. Compare analyzer results against linked execution and
hand arithmetic.

A first prototype requiring enough balance for the entire loop proved
the full-grant cases. At one unit below the threshold it lost almost
all information. Try a shorter segment bounded by the first depletion,
then analyze the unprocessed suffix from the exact residuals. Predict
4,095 payments with 4,095 credits over 4,096 visits, a one-unit refund
when the fee is two and the grant is odd, and a single payment from
a different stock on the final visit of the delayed-branch control.
Check two successive long segments, and a branch whose switch depends
on a word comparison before exhaustion.

## Does unrelated state change the conclusion?

A 5,000-unit grant and 4,096 single payments produced the exact bound
until we kept an untouched array live across the loop. Then the estimate
became 0 to 5,000. A saved word did not cause the loss. The proposed
numeric progression required a representation for the whole input,
including the contents of an unrelated owner.

Predict the original payment bound with an empty array, an initialized
array and a pair of arrays, preserving the original observations. Allow
shared symbolic input references in the unchanged state, and give
changing quantities separate variables. Check every supposedly fixed
observation on the second pass. For a control, change a fact on which
later payments depend. The checker must reject the original payment
claim if a later path can violate it.

The change restored precision for live arrays at the pool boundary. A
procedure that takes 5,000 units from an unknown grant, pays 4,096 fees
and returns the rest still failed to prove it had preserved its caller's
array. Inspection of the symbolic outcomes showed that the outer split
could take either path. The conditional form lost its tags and yielded
eight unknown or weak alternatives where the expanded form gave two.
The latter also forgot the fee. Both worked with a larger analysis
allowance. Keep the original limit and test whether a short subterm
can get room for both paths beside a much larger loop. Check both
spellings at small and large counts. The condition protects the debit.
A loop that writes to the array must still fail the preservation claim.

## Can an untouched budget be protected when the checker forgets data?

In 252 generated schedules, 335 of 504 inferred intervals were exact.
All 216 results from single, two-fee and fallback
charges were exact. The remainder involved storage, a changing queue
or a word test. Some schedules never charge or delegate the second
resource, yet its entire balance appears at risk.

Try a second sufficient rule for a zero debit. A local payment can
only spend its declared name. A foreign procedure can only spend a
name whose units can reach it through an argument, including inside
a sealed product or variant. Predict zero spending when neither is
possible under any binding, regardless of lost observations. Keep the
result conservative for an idle provider whose interface still permits
a replacement to spend. Compare the intervals on the identical generated
inputs and check both payments, both returns, the words and the capacity
against the separate model.

## A transient input followed by a regular loop

The authority rule gave 390 exact amounts. In a separate example with
one word, 2,048 visits, 4,000 calls and five slots, the first successful
pop charges two slots. The remaining failed pops each charge one call.
Linked execution spent 2,047 calls and two slots. The portable estimate
still allowed both full balances. An initial change to the queue can
prevent a useful progression from being recognized on the first visit.

Test allowing a single known symbolic successor to account for one
actual visit, then seeking a progression again. Use only the passes
already reserved for the progression test. Never extrapolate from
unproved agreement. Predict narrower bounds for the removal schedules
and no loss of prior precision. Vary the number of entries, fee, grant
and visit count, including a late branch change and a word test that
wraps. Record any extra cost in analysis precision on other programs.

The first version used the first result after every failed prediction.
It recovered all 38 missing removal amounts. A threshold sweep then
found a regression. With 195 calls and five slots, a test on the
remaining calls before each payment used to establish both exact
debits. The modified checker lost the slots result. Repeated failed
second passes spent too much of the allowance.

Distinguish two failures. If even the first output cannot be expressed
by the proposed numeric change, account for that one visit and seek a
new pattern. If the proposal describes the observation but fails for
independent residuals, fall back to ordinary iteration. Charge one
pass for a single visit and two for a longer segment. Predict recovery
of the previous threshold results without losing the queue improvement.

## When a queue shrinks, does each fee need a fresh cell?

The one-word queue now has an exact debit at 2,048 visits, but its
portable price requests 2,054 cells. The linked peak is five. Even
an untouched array can defeat the fixed-representation rule because
an array may have arbitrary capacity.

Separate the fixed cells (headers, quota owners and saved words) from
the blocks holding array data. For an operation with logical growth
bound `g`, predict the increase of total capacity plus potential is
at most `2*g`. This is the existing amortized growth law for resizing.
Check what a pure external edit can do to backing capacity at constant
cell count. If necessary strengthen the edit contract and preserve
the same guarantee across interfaces, including substituted procedures.

At a loop boundary where the number of fixed cells is constant, predict
a net cost of at most `3*g`, including the existing allowance for logical
length. Keep any cheaper bound, and retain zero when there is no
variable storage. The peak within one visit still has to be paid.
Predict a constant cell estimate at 1, 16 and 2,048 visits on the queue.
Check an unchanged array, actual removal, a procedure call, an array
that grows, unequal choice arms, and older programs against the original
baseline. Never infer constant storage from an unchanged list of names.

## Two consecutive loops

Changing the initial queue to four entries left the payment exact with
four ordinary pushes but lost it with `repeat 4`. With 48 separate
pushes the checker also lost the exact call charge. An iteration can
take two passes while the parent expression counts only one, and the
progression currently treats the entire initialized sequence as fixed.

Give an ordinary counted loop weight for both passes and make the
length of a sequence eligible for the same progression as other counts.
The spare space after growth can have only a lower bound. Test whether
tracking a changing minimum also helps, with a separate proof that
never treats a minimum as an exact observation. For a sequence with an
original identity, require the original contents if claiming identity.
Predict the same payments after both initialization forms, over queues
as long as the analysis permits. Try to disprove this with arrays that
change contents and with a branch selected by spare capacity.

## What is missing from the printed interface?

Two libraries print identical `lorenz interface` output. One wraps a single
saved word in `Box`. The other allows a choice of that word or a pair
of words. The same loop calls a publicly one-cell task 1,000 times.
Both linked programs used one cell. The portable prices were two and
1,001 cells. Neither the caller nor a reviewer could predict that
difference from the printed declarations.

Try bounding the fixed portion of storage by a range, with its endpoints
computed from types alone. A visit may switch alternatives, but across
any prefix the change in fixed cost can be at most the width of the
range. Charge that difference once across the entire loop. Keep the
one-visit peak, the backing growth from the preceding experiment, and
the cheaper of this calculation and the original bill. Predict two
and three cells at 1,000 visits, independent of count beyond the first
few visits. Check a provider that really grows its fixed cost, then
needs another temporary cell. Test an oscillating choice, zero visits,
unequal nested alternatives and a boundary that includes arrays.

Offer the aggregate numbers used for pricing and the possible quota
names as an optional public interface view. Suppress private paths,
field order, hidden type names and procedure bodies. Check the reported
facts against the same storage and authority rules that the compiler
uses. Equal resource summaries alone still do not establish compatibility.

## How many wide intervals are necessary?

The authority and loop checks gave 430 exact amounts among 504. The
one-size test cannot tell whether each of the remaining 74 estimates
must be wide. For the same 252 programs, predict the entire linked
profile from five cells upward. At five cells the one-word log, two
grants and temporary fee fit, but no resize fits. Growing capacity
`c` to `2*c` needs `3+3*c` cells, plus one if a share is held during
the attempt. Stop after the last possible write. Compare the predicted
breakpoints, dropped sequence and both total payments with `explore`
through its unbounded last interval.

For each grant, classify whether the debit ever changes, and whether
the portable endpoints match both extreme values. In a loop with no
reservation the debit must be constant here. In the two append cases
a nonzero affordable payment must vary. The greatest possible debit
for a unit fee of `a` is `a * min(visits, grant / a)` with integer
division. The least is zero. Count the uncertainty due to execution
separately from missing deductions in the checker. These bounds apply
to these generated programs with fixed inputs and no replaceable calls.


## Can a known range survive a word test?

The full profiles agreed on 793 storage intervals. Exactly 50 of the
504 charges varied. The portable checker missed 24 constant values,
all in a test of `c.balance + 2`. The current progression checks an
arbitrary residual, which can be larger than any initial balance.
Converting it to a 32-bit word loses the very condition being tested.

Keep the initial concrete visit. Validate the rest with a symbolic
residual bounded by the largest value occurring on the proposed
segment, and retain the least value as well. Prove that every successor
entails the expected symbolic result. A guard may use only facts that
survive conversion to unsigned words and wrapping operations.

Predict 454 exact results and all 50 truly variable debits still covered.
Try grants near zero and both sides of the wrap point. Make the branch
change late in the loop, including a guard using subtraction. Test the
same conditions under alternative spellings and check the earlier 360
guard controls. Keep the node and loop allowances fixed. Reject any
implementation that extrapolates a single observed choice.


## Does the spelling of a word test matter?

With the segment bound the 24 missed debits became exact. With 1,100
calls, five slots and 2,048 visits, `if c.balance` now proves 1,100
calls and five slots. The same test spelled `c.balance > 0` or
`c.balance != 0` still loses both. Predict the same result for all six
comparisons, negation and conditional selection when operand intervals
establish the truth value. Try reversing the operands and the branches.

A related failure occurs at a positive threshold. With the same data
and `c.balance - 4`, the change of branch happens at four. The whole
segment crosses a zero. Try shrinking a rejected segment inside the
existing loop allowance. Check a range of positions, including a
change at the final visit. Keep ordinary iteration available for cases
where a rate cannot be certified. Test source guards that can wrap and
mutate a neighboring resource in exactly one late visit.


## An optional payment at each visit

Of 50 variable payments, 26 already had both endpoints at the observed
extremes. In another case, a grant of 4,294,967,295 and 200 attempts at
four calls each still gave the whole grant as an upper bound. The loop
can pay on a successful write and skip that payment when storage is
short. A rate of four on every visit would be wrong, and the grant
can leave a remainder smaller than four.

Test a second interpretation of the arithmetic progression. Its index
counts **payments**. Each visit may advance the index once or leave
it unchanged. Verify this for an arbitrary remaining amount, independent
of the array and all other fields. Require a separate invariant after
the last possible charge when more visits remain. Keep facts established
by the ordinary analysis. Use its observed first alternatives to propose
a decrement, charging at most two more symbolic passes to the original
allowance. Predict the tight upper bound `a * min(n, grant / a)` for
a fee of `a` on `n` attempts, including every remainder and both orders
of setting a fee aside. Falsify with a different fee on refusal, a
change on exhaustion, a later increase in the fee and a replacement
with fewer promises. Measure generalization with an independent grid
after fixing the rule.


The first optional rule tightened 12 of 24 target intervals. Accounting
for an unknown exit before a continuation and retrying a visit with
insufficient work recovered all 24. On a new grid (seed `1331`), 51
of 600 estimates were still too wide. Test early induction of shared
facts for an initially unaffordable fee and allow a retry when *any*
outcome loses every fact. Recheck the grid.

For a separate test, remove the initial word and second grant. Use
240 fresh parameter triples (seed `42123`), with both orders of charging.
An empty array and a grant occupy two cells. At two cells every attempt
to write first must refuse. At three cells an attempt holding a fee
must refuse. At 8,192 cells all writes fit in these programs. Predict
that portable bounds contain both observed payments, with endpoints
zero and `fee * min(visits, grant / fee)`. Test the earlier grid against
its two extreme executions as well.


The empty-log test initially gave 476 tight ranges. Four cases lost the
entire amount on a write followed by a split. Rechecking them at a
higher analysis allowance recovered all four. Inspect losses hidden
inside product fields and the cost of processing an affordable first
visit. Keep the original allowance. Check consecutive visit counts
across the transition between unrolling and the rate proof for each
charge order and for a grant above and below one fee.

## Can an unknown caller use the same rule?

Moving the four-credit logging loop into a provider changed the answer.
A promise `ensures c.balance >= c.balance - 800` was unproved at 200
visits. The analogous one- and two-visit contracts were accepted. The
client knew its grant but the provider must work at any initial amount.
Can a symbolic per-visit lower bound use the same transfer even when it
is impossible to predict whether a single write will be paid?

Test proving that a visit can reduce an arbitrary field by at most a
constant and that its value never increases. Propagate this interval
across the exact number of visits. Derive the proposed bound from
observations, then check at an independent input with unrelated fields
unknown. Try a bound smaller by one, an increase on the last visit and
a fee returned only on one branch. Make a wrapper rely on this public
law. A weaker replacement may still meet the price and must fail the
client's stronger requirement. Test whether the proof works for other
kinds of numeric observations as well as balances.


The first per-field test checked decreases of up to four, no increases
and three array bounds together. The five clauses passed at 200 visits
once the first observation could cover three exits. Test whether this
costs precision for an affordable, deterministic loop. Compare independent
contracts for guaranteed pushes, single-unit debits, conditional pops and
optional writes at the same counts. Try the exact law on deterministic
changes. In particular the final length after repeated pops is the old
length minus the count with saturation at zero. For a compulsory fee
of four the final balance can include a remainder as high as three.
See whether the same algebra that composes entry and exit balances can
explain these bounds without one rule per operation.

The first version spent work on every deterministic push. Ten old
length proofs stopped passing. Reserve such a trial for branching or
when the remaining visits cannot fit. A provisional law for a compulsory
fee `a` gives the interval from `x - a` to `max(x - a, a-1)` with
natural subtraction. For a unit charge both ends coincide. For any
positive visit count `n`, predict a final balance between `x - n*a` and
`max(x - n*a, a-1)`. Use the offset `- (n*a + a-1) + (a-1)`, with
the constants calculated first. Check both probes on the same input
information before using the law. Keep the weaker law on voluntary
charges. Test substituting this contract from a client. Predict a
portable payment between `min(n*a, x-(a-1))` and `min(n*a,x)`. Compare
with actual charges `a * min(n, x/a)` using integer division. Choose
starting amounts near the first and last charge and at the word limit.

Also split one batch into two public calls. If the constants differ
only in visit count, the old and new bounds should imply one another.
Check both with a wrapper and weaken the floor and the debit separately.
Reject an extra offset, reversed order and an oversized constant.

## Can reading the balance truncate it?

A quota stores a natural number. An expression reads a 32-bit word.
Can merging two shares, opening a seal or replacing a provider make
`split q q.balance` take less than the remaining balance? Inspect
the actual typed inputs to store operations. Prove that a parsed pool
gives every individual name at most one word in total and that no
intermediate input exposes a larger amount. Check the case of zero
and a name occurring late in a context.

A first test split and merged half the word range inside a package.
The full-balance request transferred every unit. Adding one first
requested zero. A standalone contract promising zero after a request
for the observed balance failed. Its input domain includes natural
numbers above the word limit. Try the dual construction of splitting
off zero and spending the remainder. Compare both programs at zero,
one, the two middle boundary values and both ends of the word range.
Seek the smallest larger input distinguishing them in the Lean model.
Try a provider with no commitment about its output and one with the
same code that promises to restore the balance.

## Can we price two libraries together and prove one receipt per kit?

Use only the public listings for `Stock` and `Worker`. Prepare `p`
spare positions with pushes followed by trims. Try `n` assemblies,
letting a worker send the word 17 on each success. Give the worker
`n` credits. Predict `k = min(n, boards, chips / 2)` kits with
integer division. Every conforming provider should spend `k` boards
and `2*k` chips. With no commitment to preserve spare capacity,
predict `0..k` calls. Expose initial room and its change through
`send` separately. Predict that revealing just the initial room
forces one call if `p` and `k` are positive. Both promises should
force at least `min(k,p)` calls and at most `k`.

With the published rates, predict `12 + 10*p + 22*n` steps, one frame,
and `4 + 3*p` cells plus `3*(n-1) + 6` when `n` is positive. Try
four attempts with three boards and five chips. Test preparation
below, at and above two, then vary all three inputs. With ample
storage the linked worker should pay for exactly `k` messages.
Switching assembly order should preserve both results. Replacing
the worker with one that writes zero should preserve the public
prices and payments but violate delivery for any positive `k`.

The small client met these predictions. A larger one did not. With
64 attempts, no preparation and 10,000 of each component, the
linked check confirmed 64 boards, 128 chips and 64 calls. The portable
estimate admitted the entire inventory and 0–64 calls. A single
optional transition, either paying all charges or keeping everything,
cannot describe mandatory and optional charges in the same visit.

Try bounding each field on the same symbolic visit. Decrease both
bounds by the fixed charge on mandatory fields. On an optional field,
keep the ceiling and decrease the floor. Require that every first
exit fits the candidate, all remaining visits preserve it, and
exhaustion preserves the final bounds if there are visits left. Do
not increase the 131,072 unit analysis allowance. Test even when only
the last send can fail. Include changed tariffs, uneven component
counts, no stock, stock exhaustion and a refusal on the very first
assembly. Keep the old variable fee and fallback experiments as
controls.

## What did a payment buy?

In the two-library test a replacement paid the right amount and
appended zero instead of the requested word. A linked client exposed
it. Can a caller exclude this replacement using the public contract
alone? Add a way to promise that a sequence equals an input with a
short suffix of literals or by-value word arguments. Sequence
preservation should be the empty suffix. Use the same operation for
a plain array, a reservation and the sequence published by a seal.

Predict that an unchanged worker can prove an exact append. A worker
writing zero must fail, even when it preserves the credit, length and
room clauses. Removing only the new clause should restore the old
behavior. A wrapper appending two words via two calls must be able to
publish their order and derive the length. Try permutations, repeated
arguments, aliases, values at the word limit, unknown actual arguments,
an ignored result arm, zero and multiple copies in one fill, a full
buffer and a quota of zero. Check with both literal and variable
messages. Keep the original storage and payment checks.

Seek a theorem for an arbitrary sequence of provider invocations. Every
charged message should appear once, in order, following the exact prior
contents. Refusal must cost no quota and preserve the job. Count
successful operations separately from attempts. Do not infer an
equation for the entire drop trace from a contract on a returned owner.
A provider could drop a separate array before returning.

The initial suffix rule checked the worker and a two-call wrapper
but could not prove that a push followed by a trim restores the
original contents. Can the same representation handle rollback? For
a known nonempty suffix, trim should delete its last term. Pop should
also make that term available to the success arm. Test moving a final
word to another array and swapping two words via successive pops.
A pop beyond the known suffix must lose that information. Keep the
distinction between word values and unbounded natural measures when
reconstructing a popped term.

A second wrapper sends at most two messages. It tags the result with
the length of the accepted prefix. The first version established exact
charges for grants of zero and two. For one credit and two prepared
slots it still allowed zero to one, since the progress guard required
two credits. Add a separate guard for one credit and one slot. Predict
an exact one in that case. Independently of how the wrapper is
implemented, try to derive from the public clauses that it appends
exactly the paid prefix. Include lower guards on failure. Truncated
subtraction alone would permit a successful second send for free.

Cross 0–3 prepared positions with the grants 0, 1, 2, 3 and the
maximum word. Use pairs with zeros, unequal words in both orders,
equal words and the largest word. With generous storage each run
should accept the first `min(2, grant)` messages. At a smaller
allocation the number may decrease. Require exact histories across
all storage intervals where the run is admitted. Separately generate
push, fill, trim and pop programs. On known short suffixes require
proof of the precise order. Change one term without changing the
length and require rejection. Test the 64-word boundary and a
maximum-width symbolic reservation without allocating that array.

One prepared slot and two credits still give a public interval of
`0..2`. The worker must send at least the first message. The wrapper
can then return either of two different tags. Neither positive tag is
compulsory. Reject the one outcome we can exclude. Try a guarded
`ensures !job.right.right`. If it applies, a known no-delivery path
must be impossible. An unknown tag is insufficient to prove its
absence. This should subsume the special positive rule for a grant of
one by combining with the existing exclusion of a two-word result.
Predict `min(2, grant, prepared)..min(2, grant)` for every case in
the two-message grid. Try a strict subset of the required guards and
a weaker replacement. Recheck all positive guards and show why a
single negated tag is enough for an ordinary binary result.


## Which part of a release history can be public?

The provider with an extra array passed the public payment test, then
failed the complete release goal. The wrong receipt mutation also kept
the same payments. We want an observation that distinguishes these two
failures. Consider the ordered list of arrays at release. An exact
suffix of this list fixes all the words in each requested array and
allows earlier arrays. It cannot excuse an extra release at the end.

1. For the two-message client, predict `[[17,23]]` as a suffix for
   **every** conforming provider at the public price. For assembly,
   predict `[[17,17]]`. The full lists should remain unproved because
   a provider may drop a private buffer. In the selected implementations
   the full lists should still be verifiable. The extra-buffer provider
   should keep the suffix alone. Reject the wrong word and the wrong
   order even when the charge is exact.
2. For a closed group of local operations, predict the entire list.
   Check zero releases, empty arrays, several arrays in both orders,
   different branches, a branch that never runs, repeated drops and
   both sides of a fixed analysis limit. A hidden call after the
   last release must invalidate the prediction. A release after the
   last hidden call should establish a fresh suffix. An unknown prefix
   cannot be used as evidence for the complete list.
3. Test `verify` and `require` on programs where a refusal changes
   the last release. A one-word suffix of a longer array is a different
   observation. Every proved suffix must be a suffix of the actual
   observed history. Keep the old first-prefix and full-list checks.
4. Track the observations as an extra symbolic value using ordinary
   products and the current rules for loops. Aim for no changes to
   executable semantics, prices or payment guarantees. Check the effect
   on the earlier experiments, checker limits and both frozen trials.
   A successful check should imply the very same goal as the linked
   check, quantified over replacement environments.


## Does a fixed bill identify the final receipt?

Cross the existing 1,168 assembly clients with the new output checker.
Keep both stock orders, tariffs, progress assumptions and visit counts.
For each client ask for the selected providers' final receipt, one array
with exactly `k` copies of 17. Predict the portable result from the
independent payment calculation. When `lo < k`, some sends remain
optional. The public contracts should leave the output unproved.
When `lo = k`, every message is compulsory. Predict success up to the
64-word limit and an inconclusive result above it. Count the misses
separately by the number of attempts, even when the bill is exact.


## Repeated data at a known length

There are 122 fixed receipts longer than the literal limit. Test
whether materializing progressively longer suffixes is necessary.
Continue to store at most 64 terms per pattern. Let the first observed
block suggest a period and retain that description only after checking
a generic next visit. Infer the total length separately. The number
of visits alone cannot tell us how many writes succeeded.

Predict that all 644 fixed cases become provable and all 524 variable
ones still leave the full receipt unproved. Look for a second domain
using nonconstant patterns, a change of values after the first visit,
a truncated final block, a refusal, a nonrepeating suffix and an empty
or too-long request. Test reversed words, a wrong term in the middle
and the wrong number of copies. Recheck the original 64-term controls.
A long repeated initialization followed by rollback to zero should
remain a known empty sequence. The analyzer must reject a proposal
if the same step need not preserve the pattern.


For the second domain, pay one tick for a frame of samples produced by
a procedure. Vary the frame width from one to 64 words
and test zero frames, the last frame count that fits a literal result,
the next count, and clients reaching 4,096 words. Include a frame whose pattern
has a smaller period than its width. Append a partial frame or an
unrelated marker to some clients. Predict the exact number of ticks
and every sample, both from the public contract and at a linked budget.
Change one word or the number of frames in the requested result.
Lorenz should fail both checks for the changed requests.
