# Procedure postconditions

A procedure can promise **which exit it takes** and **how its owners
change**. The checker proves each `ensures` clause for all typed
arguments and every free-cell allowance, including zero. These proofs
are separate from the [budget for running the call](Pool.md#procedure-ceilings).

Try the [batch library](../examples/batch/README.md) from the repository root.

```sh
lorenz=.lake/build/bin/lorenz
"$lorenz" check examples/batch/offsets-first.lorlib
"$lorenz" check examples/batch/recover.lorlib
```

## Publishing an amount

The [ticket library](../examples/batch/ticket.lorlib) names the width of a
pending write. Its `release` procedure takes a sealed ticket and returns
an array under the same name.

```v
linear Ticket = pending measure room = width;

proc release(Ticket t) returns (array t)
    ensures t.spare >= t.room {
  open t;
  cancel t;
}
```

The left side reads the **result**. The right side reads the **original
argument**, even though the procedure consumed it. A caller can rely on
at least the original ticket width in unused cells after cancellation.

A [batch](../examples/batch/batch.lorlib) can publish both ticket amounts.

```v
linear Batch = (Ticket, Ticket)
  measure records = first.room
  measure offsets = second.room;
```

Use `first` and `second` to navigate pairs. Each storage owner exposes
the following natural numbers in contracts.

| Owner | `length` | `spare` | `width` |
| --- | --- | --- | --- |
| `array` | Initialized words | Capacity minus length | Unavailable |
| `pending` | Initialized prefix | Capacity minus prefix length, including the reservation | Slots to fill or cancel |

A [`quota(Name)`](Quotas.md) exposes one natural measure, `balance`.
For instance, `ensures q.balance >= q.balance - 1` limits a procedure
with only this input and output of that name to spending at most one.
A caller can also use the returned amount in another split.

At a sealed type, use only its published names. A client can write `job.offsets`. The private path
`job.second.room` is inaccessible. Named measures are available in
contracts only. They add no word expressions or storage. A sealed type
can publish a measure named `length` explicitly. Choose a unique
name per type. The selectors `first`, `second`, `left`, `right`, `spare`,
`width` and the keywords `measure`, `ensures` are reserved.

## Preserving initialized words

An array exposes its initialized words as `contents`. A pending reservation
exposes the same sequence, excluding the unfilled suffix. Compare a result
sequence with an input sequence using `==`. For example, the
[insertion library](../lib/insert.lorlib) includes these two promises.

```v
ensures xs.left when xs.spare >= 1
ensures xs.right.contents == xs.contents
```

The first clause requires success when the array has space. The second
requires the original words in the original order whenever the procedure
returns the right arm. It puts no condition on the left arm. A provider
that increments each word on refusal can preserve length and spare space,
but fails the second clause.

Sequence equality implies equal lengths. It leaves capacity open. For
example, a reservation can grow an array before the caller cancels it.
To preserve the spare space too, add `ensures xs.right.spare == xs.spare`.

Use `sequence` to expose a named sequence through a sealed owner.
The [ticket](../examples/batch/ticket.lorlib) and
[batch](../examples/batch/batch.lorlib) use this pattern.

```v
linear Ticket = pending measure room = width sequence prefix = contents;

proc release(Ticket t) returns (array t)
    ensures t.contents == t.prefix
    ensures t.spare >= t.room {
  open t;
  cancel t;
}
```

A wrapper can forward this observation with `sequence entries = first.prefix`.
Only the defining module can select that private field. A caller can
refer to `entries` in contracts. Sequence names share a namespace with
numeric measures. They support equality only. A call uses the equality
only if the provider publishes it.

### Appending words

Put `++ [x,y]` after the input sequence to promise that two words
follow it, in that order. Each word must be an unsigned 32-bit literal
or a by-value word parameter. Use the parameter's input value. Empty
brackets promise ordinary preservation. The contract language permits
one list of up to 64 terms. There is no runtime sequence expression.

```v
proc record(array a, word x)
    ensures a.contents == a.contents ++ [x] {
  push a x;
}

proc twice(array a, word x, word y)
    ensures a.contents == a.contents ++ [x,y]
    ensures a.length == a.length + 2 {
  call record(a, x);
  call record(a, y);
}
```

The `record` clause implies that the length grows by one. The caller
can prove both clauses on `twice` using that single promise. Swapping
the calls changes the order and breaks the first one. The
[worker](../examples/quotas/worker.lorlib) makes a similar promise
through a seal and only on a successful exit.

```v
ensures job.left.sent == job.sent ++ [message]
ensures job.right.sent == job.sent
```

### Joining arrays

An input sequence can also follow another one. These clauses come
from [`appendAll`](../lib/append.lorlib).

```v
ensures src.contents == src.contents
ensures src.spare == src.spare
ensures dst.left when dst.spare >= src.length && src.length <= 4294967295
ensures dst.left.contents == dst.contents ++ src.contents
ensures dst.right.contents == dst.contents
ensures dst.right.spare == dst.spare
```

The success clause determines every word, including the old prefix.
A replacement that writes zeros can meet the same price and preserve
both arrays on refusal. It fails the success clause. The
[replacement test](../tests/owner_contents.py) checks this with and
without the clause.

A provider that always refuses could satisfy both contents clauses.
The `when` clause rules it out. If the destination already has room
for the whole source and the copy fits the stream's 32-bit width,
the procedure must take the left exit. Free cells elsewhere in the
pool do not count as spare capacity in `dst`. The caller must still
fund the call. See [promising an exit](#promising-an-exit).

A caller can join several sequences in order and finish with a list
of words, as in `dst.contents ++ first.contents ++ second.contents ++ [marker]`.
The checker tracks at most 64 input sequence paths and 64 trailing
word terms. The paths describe whole inputs of arbitrary length. A
word list between two paths is outside this form.

For a borrowed stream, the checker recognizes a direct copy such as
`for x in src { emit dst x; }`. It proves that the output is the
complete reader sequence. It can then extend the destination's
known contents on a successful write. The caller of a procedure still
needs the procedure to publish that promise.

## Promising an exit

Place any clauses after the signature and optional `budget`, before
the opening brace. Omit separators between clauses. Every clause must
hold. For example, consider a result `(Ticket | array) a` where the
right arm means refusal.

| Clause | What a caller can conclude |
| --- | --- |
| `ensures a.left.room >= n` | If the result takes the left arm, its ticket covers at least the input word `n`. A refusal still satisfies this clause. |
| `ensures a.left` | The result always takes the left arm. A provider that always refuses fails this check. |
| `ensures a.left when a.spare >= 2` | The left arm is required whenever the input array has at least two spare slots. Either exit is allowed below the threshold. |
| `ensures a.right.spare == a.spare` | On refusal, the returned array has exactly as much spare room as the input. |
| `ensures a.left.room <= 8` | On success, the ticket requires at most eight slots. |

A path ending in `left` or `right` requires **all** its selected tags.
An optional `when` compares an input measure or a word argument with
a [bound](#bounds-on-a-selected-result) using `>=` or `<=`. The right
side may refer to another input, as in `dst.spare >= src.length`.
A caller can use the promise whenever it can establish the guard. For example, `ensures s.right when s.depth <= 0`
promises that an empty stack takes the right exit. Every call must meet
the resource ceiling, even if a guard is false.

Join tests with `&&` to require several resources at once. In the
[assembly contract](../examples/stock/stock.lorlib), one board and two
chips together force success. Two independent clauses force refusal
if either part runs out.

```v
ensures stock.left when stock.boards >= 1 && stock.chips >= 2
ensures stock.right when stock.boards <= 0
ensures stock.right when stock.chips <= 1
```

The checker assumes each comparison when proving the clause. A wrapper
can use it only after establishing every condition. Guard order is
irrelevant for [replacement](Modules.md#checking-replacement).
`&&` here joins comparisons of natural measures. This syntax applies to
exit guards only.

### Excluding an exit

Write `!` before the result path to rule that path out. For example,
the [two-message wrapper](../examples/quotas/pair.lorlib) returns one
of three tags. The left arm delivered both words. The two nested right
outcomes delivered just the first or neither. With one slot and one
credit available it must deliver at least the first.

```v
ensures job.left when job.credit >= 2 && job.room >= 2
ensures !job.right.right when job.credit >= 1 && job.room >= 1
ensures job.right when job.credit <= 1
ensures job.right.right when job.credit <= 0
```

The exclusion applies to the whole path. It allows `job.left` and
`job.right.left`. Requiring `job.right.left` alone in the second
clause would forbid successful delivery of both words. An unknown
path proves neither its presence nor its absence. Negation is allowed
only for exit tags.

### Bounds on a selected result

A path ending in a measure constrains the amount **only when all
selected tags occur**. With no tags, the bound holds unconditionally.
Sum selectors are allowed only on results. Use `>=` for a lower bound,
`<=` for an upper bound or `==` for both. The checker expands a numeric equality
into its two inequalities and prints them separately.

The right side can be an unsigned 32-bit literal, a by-value `word`
parameter or an input measure. A word or measure can have an offset
`- d`, `+ g` or `- d + g` with unsigned 32-bit literals. Calculations
use natural numbers. Subtraction stops at zero **before** addition,
which can exceed 4294967295 without wrapping. At two, `x - 5 + 3`
gives three. At seven it gives five. The language of bounds excludes
`saved` values, word computations and array contents.

The combined form describes consuming up to `d` items, then adding
exactly `g`. Consider a procedure that pops up to 200 words and appends
100. Its contract says `ensures a.length == a.length - 200 + 100`.
Calling it twice yields `a.length - 300 + 100`. The second call uses
the 100 items added by the first before it can remove any more of the
original items. The [composition test](../tests/laws.py) checks both
the published facts and the words returned.

## Reusing a slot

The [stack](../lib/stack.lorlib) exposes `depth`, `room` and the sequence `items`. The
[exchange procedure](../examples/lib/stack-replace.lorlib) calls
`stackPop`, then `stackPush` only on the successful exit.

| After the call | Guaranteed by the interface |
| --- | --- |
| Pop from a nonempty stack | Left exit, depth `d - 1`, room `r + 1` |
| Push to that successor | Left exit, depth `(d - 1) + 1`, room at least `(r + 1) - 1` |
| Pop from an empty stack | Right exit, both measures and all items unchanged |

The first success guarantees room for the second call even when the
pool has zero free cells. The exchange publishes both exit guards,
exact depth and a lower bound on room after success. At zero depth
the pop must take the right exit. At positive depth the successful
exchange returns to exactly the entry depth. Its client separately
checks the old and new top words.

```sh
"$lorenz" check lib/stack.lorlib
"$lorenz" check examples/lib/stack-replace.lorlib
"$lorenz" check examples/stack.lor
```

The [drain](Resumption.md#prove-two-yields) uses the same rules to
promise completion at zero and a successor with one fewer word on
every yield.

## Proving a retry

The [recovery library](../examples/batch/recover.lorlib) first proves a
contract for an arbitrary batch. Its private tickets can be any width.

```v
proc reopen(Batch job) returns (array records, (pending | array) index)
    ensures index.left when job.offsets >= 2
    ensures records.contents == job.entries
    ensures index.left.contents == job.positions
    ensures index.right.contents == job.positions
    ensures index.left.width >= 2 {
  call abandon(job) as (records, index);
  issue index 2;
}
```

The `abandon` contract promises `offsets.spare >= job.offsets`.
When the guard holds, the returned index has room for `issue index 2;`
even if no free cells remain. Asking for three slots breaks the proof.

The second procedure tries to book a batch and reopens the index on
success. It returns a nested choice and the records array.

```v
proc recover(array records, array index)
    returns (((pending | array) | array) index, array records)
    ensures index.left
    ensures records.contents == records.contents
    ensures index.left.left.contents == index.contents
    ensures index.left.right.contents == index.contents
    ensures index.left.left.width >= 2 {
```

| Returned path | Meaning in this implementation |
| --- | --- |
| `index.left.left` | Booking succeeded. The caller gets a fresh reservation for two offsets. |
| `index.left.right` | Booking failed. The caller gets the index array back. |
| `index.right` | A retry after a complete booking failed. The first clause rules this out. |

Both reachable paths preserve the original records and index words.
Booking and cancelling may still change the two capacities. On success,
`book` promises `job.left.offsets >= 2`. That discharges
the guard on `reopen`. The checker can eliminate its refusal arm using
only the published contract. Removing either promise breaks the proof.
The original booking can still fail. Use a [pool delivery claim](Pool.md#questions-you-can-ask)
to require specific data across pool sizes.

## What the checker tracks

A call contributes its result types and declared clauses, even within
the same file. The checker substitutes the caller's bounds into each
promise. Multiple lower bounds on a result combine by pointwise maximum.
An upper bound must follow from a known ceiling. A ticket covering at
least three writes might require more. To prove that a fill leaves at
least the old spare minus three, the caller needs an **upper** bound of
three on the width.

The checker discards an exit when a single observation on that exit
would need to be both above and below incompatible bounds. After
substitution, it checks whether a retained upper bound plus one is at
most the combined lower bound for **every** input. For example,
[primed](../examples/lib/primed.lorlib) pushes one word onto each of two
arrays before calling a [paired reader](Resumption.md#pair-two-readers).
The first completion arm returns a first array with length at least one
and at most zero. The second arm makes the same impossible promise about
the second array. Only a yield remains. Equal or crossing bounds leave
the exit possible. The test is sufficient and can miss contradictions
between different observations.

The analysis follows tags through `match`, tracks both outcomes of an
unknown word test and refines the length on each arm of `if pop`.
A fixed-length loan preserves length and spare. A counted `repeat`
passes the possible outcomes of one iteration to the next. For example,
`push a 1; trim a;` preserves length and leaves at least the original
spare. A lone `trim` on a possibly empty array cannot promise a new slot.

A numeric bound can mention only one input per clause. The checker can retain
separate bounds from several inputs, but cannot express the sum of
two unknown lengths. It can also lose information after converting an
owner size to a word, or when a proof needs a relationship between an
exit tag and an earlier input that has already gone out of scope.
A known upper bound below 2³² permits a natural measure to survive a
word read. The [word analysis](../Lorenz/WordFlow.lean) evaluates short
expressions on known operands with the ordinary wrapping operators.
It can also carry ranges through addition and subtraction when either
every result wraps or none does. Comparisons can decide a branch when
every pair of values in the operand ranges gives the same answer.
A strictly positive lower bound suffices to prove a true word test.
With zero and a positive value both possible, it keeps both branches.

The checker tracks an ordered list of input sequences and an exact suffix. Moves,
reads, reservation and cancellation preserve this information. A
known push or constant fill extends it. A zero-width fill needs no
information about the value. Trimming within the suffix undoes a push.
A successful `if pop` also makes that final word available to its arm.
For instance, pushing `x` and `y` on one array and popping both into
a second array restores the first and appends `[y,x]` to the second.

Trimming beyond the known suffix, a mutable loan, a write with unknown
data or crossing 64 appended words can lose the exact sequence.
The [output analysis](Verification.md#portable-releases) can also
describe repeated words from an initially empty buffer. The public
clause for an append to an arbitrary input still allows up to 64 terms.
Length and spare capacity have separate bounds. A general transformation
may need a separate proof, as in [sorted insertion](Refinement.md), or
a concrete delivery check. These observations cost no Lorenz steps or cells.
The checker never compares runtime arrays to infer a clause.

Each type can declare up to 64 measures and sequences in total. Each
procedure can declare up to 64 clauses after expanding numeric equalities.
A sequence equality counts once. Each exit guard permits 64 comparisons. A projection
can contain up to 64 selectors. The analysis keeps at most 128 alternatives
and 128 upper bounds per observation. When a product has too many
alternatives it keeps facts shared by the alternatives on each side.
It removes redundant upper bounds before and after call substitution,
then keeps a deterministic selection of independent bounds at the limit.
It starts with 131,072 units per input
alternative and distinct guard. Clauses with the same guard share an
analysis. If a natural subtraction prevents an upper proof, the checker
can try one threshold where a retained bound starts to suffice. It
checks both sides independently, with no recursive splitting. This can
add two analyses per clause and input alternative.

### Long loops

Loops divide the allowance among visits and live alternatives. When
the remaining allowance cannot cover four times the body's weight per
visit, the checker can try an [arithmetic progression](../Lorenz/Progression.lean).
This leaves room for a later change of guard to expose two independent
binary choices. If only one proposal is left and ordinary iteration fits,
the checker prefers iteration.
One visit suggests the rate. For example, a balance changing from
5,000 to 4,998 suggests a debit of two. To use that rate, a second pass
starting at `x + 2` must give exactly `x` for every residual in the
proposed segment. The checker bounds each variable by the endpoints.
For example, after the first debit the balance cannot exceed 4,998.
Each changing amount has its own variable. An array can have a changing
length even when its contents are unknown. A changing lower bound, such
as the minimum number of spare cells, remains just a lower bound.

The pass must preserve all retained facts about other fields, including
the origins of unchanged sequences. The proof must work at every storage
size. The checker uses the rate up to the next possible depletion, then
tries again from the resulting amounts. See the
[two-stage example](Quotas.md#switch-resources-on-exhaustion).

When a unique successor fails to fit a numeric pattern, the checker
can take that one visit and look for a new pattern. A segment of one
visit costs one pass at twice the body's weight. A longer segment
uses two such passes. If the pattern fits the observation but fails
the second check, the checker can try half as many visits from the
same starting point. It spends the same allowance for a failed check.
A shorter prefix can end before a later change of guard. If no length
works, the checker returns to ordinary iteration.

The segment search leaves at least half the allowance for other checks.
The [loop checker](../Lorenz/Iteration.lean) divides the
remaining allowance evenly when that covers the body for each live
alternative. Otherwise it tries to fund at least two alternatives on
the next visit. With one incoming alternative, a pass that loses a
known field can be retried once at four times the body's weight.
Both attempts come out of the remaining allowance.

Sequencing and iteration use the same rule for multiple possible inputs.
If the next operation fits once but its weight exceeds the share for each
input, the checker tries to join them. It keeps common observations and
can combine numeric bounds into one interval. It checks that both inputs
imply each proposed interval. Losing an exit tag, sequence identity or
symbolic reference to an input prevents the join.

The checker combines duplicate outcomes. If a pass returns
exactly the same list of alternatives it started with, that list
is an invariant for the remaining visits. The actual storage can
still change, and different branches may execute.

Three other checks can preserve information when the visits differ.

* With a known balance, count [payments](../Lorenz/OptionalStep.lean).
  Each visit must either move one step along the proposed progression
  or leave the selected amounts alone. If there are more visits than
  affordable payments, verify that the remainder survives every later
  visit. With 11 credits and an optional fee of four, this proves a
  charge of zero to eight, even for 200 attempts. A single merged
  interval that still permits a debit or no change can trigger the
  same check.
* If one field must decrease on every visit, use the visit count
  as the index. Decrease the floor of an optional balance but keep
  its ceiling fixed. Verify the proposed transitions on all outcomes
  and check that any visits after exhaustion preserve the endpoint.
  In [assembly with receipts](Portable.md#send-one-receipt-per-kit)
  both parts can be spent even when the attempted receipt fails.
* For an unknown caller, check the [change to one field](../Lorenz/Change.lean)
  with all other fields unknown. For a proposed debit `d`, test both
  `x + d` for any natural `x` and an arbitrary amount below `d`. A
  mandatory four-credit fee leaves at most three credits when short.
  The upper bound after 200 attempts is `c.balance - 803 + 3`, the
  larger of three and the initial balance less 800. The lower bound
  is `c.balance - 800`. If a fee can also be skipped, the upper bound
  may be the full original amount. See the [log](Quotas.md#budget-a-whole-log).

These checks use the ordinary transfer, including public contracts at
calls. Each combines its proved bounds with those of ordinary iteration.
If too few units remain for all visits, the checker can try a weaker
invariant. It keeps observations shared by the two most recent sets of states, then checks
the body again starting with only those observations. Every successor
must preserve the proposed invariant. The checker loses precision if
that fails or the allowance runs out.

Exceeding a limit during analysis discards information. An unknown arm
remains possible. A `cannot prove ensures` error reports the first
unresolved observation, such as another possible exit or a missing
upper bound. It also flags input alternatives merged at the shape limit.
The clause may still hold at runtime. For example, a caller can lack a
bound simply because the callee did not publish it.

[Clause.Holds](../Lorenz/Post/Path.lean) defines the meanings of the clauses.
[Fact.check_sound](../Lorenz/Post/Split.lean) and
[Procedure.obeys_declared](../Lorenz/Pool.lean) connect accepted clauses to
execution. [Fact.publish_sound](../Lorenz/Post.lean) justifies what a caller
can use. See the [request proof](../Lorenz/Request.lean) and
[replacement rules](Modules.md#checking-replacement).
