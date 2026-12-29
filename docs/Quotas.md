# Delegating a resource

A quota is an owner of a quantity. Pass a procedure two units out of five
and it can spend at most those two, provided it gets no other units of the
same kind. It can return unused units, pass some to another procedure, or
carry them in a suspended job. A quota's **name is part of its type**.
A unit of `Calls` cannot be merged into `Bytes`.

Here is a complete [named pool](Pool.md). It spends one of its three calls
and returns two.

```v
pool steps 6 cells 2 frames 0 spends (Calls = 1)
  with (quota(Calls) budget = 3) {
  if split budget 1 as fee {
    spend fee;
  } else {}
}
```

The trace starts with the application grant. The last line gives Lorenz's
execution costs. The two cells hold the original owner and its share.

```text
quota Calls grant 3
quota Calls split 1
quota Calls spend 1
quota Calls return 2
grant=6 work=6 cells=2 frames=0
```

## The rules

Put `with (quota(Calls) q = 5, quota(Bytes) b = 10)` immediately before
the opening brace, with or without a budget. Up to 64 entries are allowed.
Each needs a distinct resource name, a distinct local name and an unsigned
32-bit literal. The top-level pool chooses those initial amounts. A library
cannot introduce a grant. A resource name identifies one unit of account
throughout the program, including its imports.

| Source | Effect on live owners |
| --- | --- |
| `q.balance` | Read the amount as a word. A copy of the number has no spending authority. |
| `if split q e as part { ... } else { ... }` | Evaluate `e` once. On success the first arm gets the remainder as `q` and exactly the request as `part`. The second arm gets the original `q` on shortage. |
| `split q e;` | Replace `q` with a choice. The left payload is the pair (remainder, share). The right payload is the original owner. |
| `merge part into q;` | Consume `part` and add its remaining units to `q`. Both types must match. |
| `spend part;` | Consume the whole owner and record its remaining amount as spent. |

The pool must finish with precisely its original grant **names and types**.
Lorenz records their balances as returns and releases their cells. To spend
everything, split by `q.balance` and spend the share. The remaining owner
has balance zero. There is no implicit loss of a leftover share, even
one with balance zero. Use `merge`, `spend`, or return the owner to the
caller. Both arms are checked for ownership even if a guard is constant.

The conditional form expands to the following ordinary operations.
The [division example](../examples/quotas/divide.lor) returns the choice
across a procedure boundary. The [equivalence proof](Verification.md#equivalence-after-admission)
covers any behavior in the two arms, including calls to a replacement.

```v
split q 2;
match q {
  left {
    unpack q as q part;
    spend part;
  }
  right {}
}
```

### What can fail?

* A request larger than the balance takes the refusal arm. It leaves the
  balance unchanged and needs no extra cell. A zero request succeeds
  and yields a real owner.
* A successful split needs one additional cell. Lacking this cell denies
  admission, just like lacking storage for a saved word. That failure
  cannot select the shortage arm. Use a fallible array reservation for
  storage-dependent control flow.
* A checker limit can make a proof inconclusive. It does not change the
  behavior of the program.

Each grant, return, merge and spend costs one step. A split costs the
expression plus two steps on success or one on refusal. Grant and
successful split each allocate one cell. Return, spend and merge release
one cell each. Structural routing is free. The balance contributes zero
to the logical input size used by a procedure price. The price of
holding one owner is independent of the number it contains.

### Taking the whole balance

Transfers use natural arithmetic. A parsed pool grants at most one
word per name. Splits, merges and calls keep every individual balance
within this limit, even inside a sealed owner. Thus reading `q.balance`
is [exact](Verification.md#named-quotas). The request is an ordinary
[32-bit expression](Scalar.md#rules-for-words) and can wrap *before*
the split. If `q.balance` is 4,294,967,295 then `q.balance + 1` requests
zero. A postcondition such as `ensures q.balance == q.balance - 1`
uses natural subtraction truncated at zero. It describes spending the
smaller of one and the original balance when this is the sole input and
output for that resource.

Inside a parsed pool, `if split q q.balance as t { spend t; } else {}`
spends the whole balance. A separately checked library must handle
arbitrary natural input balances in Lean. For example, an input of
2³² would read as zero. To publish an unconditional zero result, keep
an empty share and spend the rest. A zero request always succeeds.

```v
proc empty(quota(Calls) q) ensures q.balance == 0 {
  split q 0;
  match q {
    left { unpack q as rest q; spend rest; }
    right {}
  }
}
```

## Price, authority and delivery

Build once with `lake build`. Run the examples from the repository root.

```sh
lorenz=.lake/build/bin/lorenz
q=examples/quotas
"$lorenz" trace "$q/delegate.lor"
"$lorenz" portable "$q/delegate.lor"
"$lorenz" check "$q/idle.lorlib" --against "$q/process.lorlib"
"$lorenz" relink "$q/delegate.lor" "$q/process.lorlib" "$q/idle.lorlib"
```

The last command intentionally fails. The [client](../examples/quotas/delegate.lor)
delegates two of five calls. The [provider](../examples/quotas/process.lorlib)
uses one and returns one. The caller recovers four in total. The
[idle replacement](../examples/quotas/idle.lorlib) fits the same price and
returns both. Neither implementation drops an array. The spending promise
detects the change.

The [stronger interface](../examples/quotas/exact.lorlib) adds a single
balance equality to the same implementation. The estimate remains 11
steps, three cells and one frame. The portable spending range contracts
from `Calls=0..2` to `Calls=1`.

Both clients declare `spends (Calls = 1)`. On the first, `portable`
reports the following result.

```text
portable spending=[Calls=0..2]
header spending unproved (require with --spends Calls=1)
```

On the second, it prints `header spending proved`. Reporting the
interval succeeds in either case. Add `--spends` to make an unproved
payment a command failure. Even with a different request on the
command line, the header line refers to the original source promise.

```sh
"$lorenz" portable "$q/exact.lor" --spends Calls=1
"$lorenz" portable "$q/divide.lor" 30 11 1 --spends Calls=1,Bytes=0
```

| Question | Check |
| --- | --- |
| What did the selected implementation do at one size? | `trace FILE S C F` lists grants, decisions, merges, payments, returns and drops. |
| What will this linked program spend at every size from C up? | `verify FILE S C F --spends Calls=1`. Combine with `--drops` or a first-drop prefix. |
| What is the least sufficient C? | `require FILE S F --spends Calls=1`. |
| What can a conforming procedure spend? | `portable FILE [S C F]` reports conservative intervals from public contracts. Add `--spends Calls=1` to require proof of an exact amount. |
| Which results does the client publish? | `portable FILE --published 17 23` proves the complete ordered list `[[17],[23]]`. `portable FILE --header` also enforces every declared spending bound. |
| Which releases survive replacement? | `portable FILE --suffix 17,23` proves that the last array is `[17,23]`. Use `--drops` for the whole list. |
| Do two linked programs agree? | `compare LEFT RIGHT C` compares all dropped words in order and total spending per granted name, given sufficient funding. It ignores how payments were subdivided and when they occurred. |

In a header, write `spends (Calls = 1, Slots = 0)` after the budget and
optional `delivers`, before `with`. Amounts can be single words or
inclusive intervals. For instance `spends (Calls = 1..2, Slots = 0)`
admits one or two calls and requires zero slots spent. An exact amount
is a range with equal endpoints. For an upper limit of two, write
`0..2`. The same spelling works in `--spends` with decimal endpoints.

The checker also uses [conservation at calls](../Lorenz/QuotaFacts.lean).
With one `Calls` input, each returned `Calls` balance is at most that
input. For example, give a procedure one unit and spend it on return
if it is still available. The total is exactly one for every provider.

Several inputs of the same name can be merged. The checker uses their
sum when it knows a numeric ceiling for each. It can still lose track
of the total after a procedure splits one input into several outputs.

`delivers` lists **every** release, and a replacement may drop private
arrays. If `portable --header` cannot prove a list that the message also
shows as the known suffix, use `--suffix` if only those final releases
matter. For a complete public result mark the intended arrays with
`publish` and use `publishes` or `--published`.

A claim selects names. Unlisted resources are still conserved. An absent
grant fails even a range containing zero. A portable check requires the
**entire** inferred interval to lie within the requested bounds.
Only `check` and `relink`, plus `run`, `trace` and `verify` without explicit
budgets, enforce the original linked header. The portable check uses the
header's budget by default. Its optional `--spends` is a separate request.
The reported intervals hold at every storage size at or above the
portable quote. [The checker](../Lorenz/QuotaBounds.lean) starts with
all storage sizes, then narrows the range by ruling out allocation
failures at the quote. An interval can still include unreachable spends.

## Who chooses the grant?

A source author can change the starting balance without changing any
payment. If you get a whole pool from another author, give the runner
its own limits. The following check permits the pool to take up to
three boards and five chips. It also requires proof that every conforming
provider spends exactly two boards and four chips.

```sh
"$lorenz" portable examples/stock/line.lor --allow Boards=3,Chips=5 --spends Boards=2,Chips=4
"$lorenz" trace "$q/delegate.lor" --allow Calls=5
"$lorenz" trace "$q/delegate.lor" --allow Calls=4
```

The last command rejects the request for five calls before execution.
That pool spends only one. Limiting what a program **can receive** and
checking what it **will spend** answer different questions.

* With no `--allow`, the pool declaration sets the initial amounts.
* With `--allow`, every declared name needs an entry, including for a
  zero grant. A permitted name may go unused. Amounts are unsigned
  32-bit decimal maxima, with up to 64 distinct names.
* `--allow -` requires a program with no grants.
* The option works with `check`, `portable`, `funding`, `run`, `trace`,
  `verify`, `require`, `explore`, `compare` and `relink`. It applies to
  both programs in a comparison and both versions of a relinked client.
  An explicit step, cell and frame budget leaves this check in force.

This policy applies per invocation. It does not maintain balances between
runs, control the cost of checking source text or authorize real-world
access on behalf of the runner.

## Peak and net

Use `funding` to see both what the caller must put up and what it
ultimately pays on the selected path.

```sh
"$lorenz" funding "$q/delegate.lor" --allow Calls=9
```

```text
minimum draw=11 work=11 cells=3 frames=1
quota Calls peak=5 net=1 returned=4
```

The caller advances five calls and gets four back. The unused headroom
of four in its allowance never enters the program. Starting with nine,
the caller finishes with eight. A program with no quotas produces only
the first line. The charge for a given resource can change with storage,
so `funding` accepts a cell count like `funding FILE 8`.

The [same demand calculation](../Lorenz/Resource.lean) covers steps, storage,
frames and application units. An operation first needs a quantity and
then gives some back. Joining a share of two requires two units to exist
and leaves both available. Paying those two requires the same amount
and gives none back. Adding up debits alone would miss a transfer that
uses funds before they arrive. [Replay](../Lorenz/QuotaDemand.lean) checks
the sequence. The type checker separately tracks who owns each share.

## One slot for a batch

The [batch client](../examples/quotas/lease.lor) holds a slot while making
4,096 attempts to process a call. Read its [public contract](../examples/quotas/exact.lorlib)
as “take one call if any remain”. After nine attempts the balance is zero.
Every later attempt still needs work and a frame.

```sh
"$lorenz" portable "$q/lease.lor" --allow Calls=9,Slots=1 --spends Calls=9,Slots=0
"$lorenz" funding "$q/lease.lor" 4
```

Both commands give **four cells**. Two hold the original grants, one
holds the slot and one suffices for a temporary fee. All the owners
at the boundary of each visit have a [fixed footprint](Prices.md#storage-across-visits).
The body can reuse the fee cell on the next visit, even under substitution.
The [hand calculation](Portable.md#price-a-batch) gives 24,584 steps
for admission. The selected provider uses 16,410 because its unsuccessful
attempts are cheaper. All nine calls are spent and the slot is returned.

## Switch resources on exhaustion

The [priority example](../examples/quotas/priority.lor) asks for one free
pass on each of 3,000 visits. If there are no passes, the fallback
costs two credits. The first 1,200 visits consume the passes. The
remaining 1,800 cost 3,600 credits out of 5,000.

```sh
"$lorenz" portable "$q/priority.lor" --allow Passes=1200,Credits=5000 --spends Passes=1200,Credits=3600
"$lorenz" funding "$q/priority.lor" 3
```

The portable check proves both payments with 24,004 steps, four cells
and no call frames. The linked run takes 18,604 steps and three cells.
It returns 1,400 credits. This example needs one alternative, two
ordinary splits and a [loop proof](Postconditions.md#long-loops). The
same rule works when a public procedure contract specifies the debit.

## Drain a cache

In [this pool](../examples/quotas/cache.lor), a cache starts with one
entry. Removing it costs two reads. A miss costs one call. In 2,048
attempts only the first finds an entry. The analyzer proves the first
removal and then proves a rate of one call for the remaining visits.

```sh
"$lorenz" portable "$q/cache.lor" --spends Calls=2047,Reads=2
"$lorenz" funding "$q/cache.lor" 5
```

Two grants and the array header cost three cells. Initializing the
entry adds three [charged cells](Prices.md#storage-across-visits).
No visit grows the array. Every visit can reuse the same temporary
cell, for **seven cells** in the portable estimate. The step bound
is 20,491 and no frames are needed. Execution uses 14,348 steps and
five cells because the array actually holds just one word. It returns
1,953 calls and three reads.

## Pay for a write

The [charge example](../examples/quotas/charge.lor) sets a fee aside.
Writing the balance commits the fee. A refused reservation returns
the fee to its original owner. In both cases, only `q`, `out` and the
word parameter `amount` remain in scope.

```v
if split q amount as fee {
  reserve out amount upto 1 {
    fill out q.balance;
    spend fee;
  } else {
    merge fee into q;
  }
} else {}
```

Both arms of `reserve` must return `out` as an array. Other owners can
be consumed or created as long as the outputs agree. For a computed
width, replacing `reserve` by `issue out amount upto 1;` followed by a
`match` gives the [same admitted traces](Verification.md#equivalence-after-admission).
A literal `issue out 1;` saves one step by skipping expression evaluation.

```sh
"$lorenz" explore "$q/charge.lor" 0
"$lorenz" trace "$q/charge.lor" 59 6 1
"$lorenz" require "$q/charge.lor" 59 1 --spends Fuel=3
```

With six cells, only the first two of five writes succeed. The array
contains `[2,1]`. Each later attempt refunds the fee, leaving one of
three units unused. Nine cells guarantee all three payments.

## Budget a whole log

Try 200 writes, each costing four credits on success. The
[inline loop](../examples/quotas/log.lor) starts with 801 credits. The
[library](../examples/quotas/record.lorlib) must accept **any** initial
balance and array. Its first two promises limit the charge to 800 credits
and forbid an increase in the balance.

```v
ensures c.balance >= c.balance - 800
ensures c.balance <= c.balance
```

Three more promises bound the change in length and spare capacity. They
permit zero new entries. The [client](../examples/quotas/batch.lor) can
prove its spending range from the published promises alone.

```sh
"$lorenz" interface "$q/record.lorlib"
"$lorenz" portable "$q/log.lor" --allow Credits=801 --spends Credits=800
"$lorenz" portable "$q/batch.lor" --allow Credits=801 --spends Credits=0..800
"$lorenz" compare "$q/log.lor" "$q/batch.lor" 3
"$lorenz" funding "$q/batch.lor" 386
"$lorenz" require "$q/batch.lor" 2260 1 --spends Credits=800
```

The portable estimate buys enough room for every reservation.
In the inline loop this proves an exact debit of **800**. At the
call boundary the five promises still allow a provider that records
nothing and spends nothing. The portable range there is **0..800**.

Calling the library adds one step and one frame. The portable estimate
goes from 2,404 steps to 2,405. Both versions have a 603-cell bound
and, with this implementation, identical drops and payments from three
cells up. For the linked client, a draw of 2,260 steps suffices there.

| Cells | Writes | Spent | Returned |
| ---: | ---: | ---: | ---: |
| 3 | 0 | 0 | 801 |
| 4 | 1 | 4 | 797 |
| 386 | 128 | 512 | 289 |
| 387 and above | 200 | 800 | 1 |

The last resize needs the old 128 cells and the new 256 together with
the array header, grant and fee. This gives **387** cells. A provider
that spent on refusal would meet the same five promises. At three cells
it could debit 800 credits and return an empty log. Use a linked check
for an exact result or require a stronger [procedure law](Lean.md).

## Retry without paying twice

The [worker](../examples/quotas/worker.lorlib) holds a quota and an outbox.
It sets one call aside, tries to reserve the next slot, and commits the
payment only after writing the message. On refusal it merges the fee
back. Cancellation returns both the outbox and the unused grant.

```sh
"$lorenz" explore "$q/retry.lor" 0
"$lorenz" trace "$q/retry.lor" 47 8 1
"$lorenz" require "$q/retry.lor" 47 1 --spends Calls=1..2,Slots=0
"$lorenz" require "$q/retry.lor" 42 1 --drops 99 17,23 --spends Calls=2,Slots=0
"$lorenz" portable "$q/retry.lor" 59 18 1 --spends Calls=0..2,Slots=0
```

| Free cells | Outcome | Steps | Calls spent | Slots spent |
| --- | --- | ---: | ---: | ---: |
| 0–7 | The mandatory allocations need eight cells | — | — | — |
| 8 | Release the cache, retry 17 successfully, refuse 23 | 47 | 1 | 0 |
| 9 or more | Deliver 17 and 23 on their first attempts | 42 | 2 | 0 |

The [client](../examples/quotas/retry.lor) starts with five calls and one
slot. It delegates two calls and holds the slot until cancellation.
The linked client can guarantee one or two payments from eight cells up.
No minimum size guarantees exactly one payment, since the cost changes at
nine. Every conforming implementation leaves the slot unspent. The public
contracts allow zero to two calls. Every paid send must now append
the requested message. The additional [Lean law](../Proofs/Worker.lean)
proves exactly when the selected worker can grow a full buffer.

## What a payment buys

The [worker](../examples/quotas/worker.lorlib) publishes an ordered
sequence called `sent`. A successful send appends its argument and
deducts one credit. A refusal keeps both the credit and earlier words.
The negative test that changed `fill out message;` to `fill out 0;`
fails at the first [data promise](Postconditions.md#appending-words).

```v
ensures job.left.sent == job.sent ++ [message]
ensures job.right.sent == job.sent
```

The [wrapper](../examples/quotas/pair.lorlib) tries two messages and
stops at the first refusal. The [client](../examples/quotas/pair.lor)
prepares two positions. It sends 17 and 23 and recovers the log by
cancelling the returned job.

```sh
"$lorenz" interface "$q/pair.lorlib"
"$lorenz" portable "$q/pair.lor" --allow Calls=2 --suffix 17,23 --spends Calls=2
"$lorenz" require "$q/pair.lor" 46 2 --drops 17,23 --spends Calls=2
```

| Exit | Words added | Calls paid |
| --- | --- | ---: |
| `job.left` | `[17,23]` | 2 |
| `job.right.left` | `[17]` | 1 |
| `job.right.right` | `[]` | 0 |

The [wrapper proof](../Proofs/SendPair.lean) applies to every
implementation meeting that public interface. If `k` messages are paid
for, the worker's buffer contains exactly its previous words followed
by the first `k` arguments. With two credits and one prepared position
the client can prove `Calls=1..2` by
[excluding the last exit](Postconditions.md#excluding-an-exit).
With two positions the portable price is 53 steps, 16 cells and two
frames. The selected code needs 46 steps, five cells and two frames.

For a longer session, the [proof of ordered delivery](../Proofs/Session.lean)
allows a different provider on every attempt. Each success adds the
next accepted message exactly once. If there is one credit and one
spare position per request, every message succeeds. This theorem also
covers launch and cancellation. The counts describe Lorenz events and the
returned buffer. They make no claim about an external transport.

## Which drops count?

Use `publish a;` for a client result. It consumes the array at the
same cost as `drop a;` and marks the release in the audit trace.
Only a pool can publish. The checker enforces this rule inside every
procedure, including untaken arms and zero-visit loops.

In [results.lor](../examples/quotas/results.lor), a second call separates
the two publications. A provider may use temporary storage during that
call. The client can still prove the complete result and payment.

```sh
lorenz=.lake/build/bin/lorenz
file=examples/quotas/results.lor
"$lorenz" portable "$file" --header --allow Calls=3
"$lorenz" require "$file" 22 1 --published 17 23 --spends Calls=2
"$lorenz" trace "$file" 22 3 1
```

Five cells suffice across providers. The linked minimum is three.
Each output is released before the
next call. Publication records words in a receipt. Lorenz counts the live
array storage, and the WebAssembly bill separately counts the compiled
receipt image. The complete trace still exposes private releases to its
reader. A publication boundary provides no confidentiality.

For example, a pool publishes `[99]` and then `[23]`. Between them, a
procedure drops `[17]`. The full audit is `[[99],[17],[23]]` and the
suffix `17 23` matches. The claim `--published 17 23` fails. The
[experiment](../experiments/review/publication.py) checks this case
against two compatible providers.

`drop` makes an array's initialized words observable. A call can drop a
private temporary before returning a perfectly good result. The caller
can decide which part of the sequence matters.

| Requested observation | `[[17,23]]` | `[[],[17,23]]` | `[[17,23],[]]` | `[[0,17,23]]` |
| --- | --- | --- | --- | --- |
| `--drops 17,23` | Yes | No | No | No |
| `--suffix 17,23` | Yes | Yes | No | No |
| `--suffix - 17,23` | No | Yes | No | No |
| `--suffix -` | No | No | Yes | No |

Use these options with `portable`, `verify` and `require`. The argument
`-` means one empty array. A bare `--drops` requires no arrays at all.
A suffix needs at least one array. A header's `delivers` clause still
refers to the entire list with the linked providers. A portable query
uses only the observations explicitly requested, or every clause with `--header`.

```sh
"$lorenz" portable "$q/pair.lor" --suffix 17,23 --spends Calls=2
"$lorenz" verify "$q/pair.lor" 53 16 2 --suffix 17,23 --spends Calls=2
"$lorenz" require "$q/pair.lor" 46 2 --suffix 17,23 --spends Calls=2
```

The [public proof](../Proofs/SendPair.lean) covers every conforming
provider. Each procedure call may have released private buffers, so
the analysis forgets earlier drops. It keeps any guarantees about
the values returned. After cancellation the client drops the returned
log. That establishes the final array even though `portable` cannot
prove `--drops 17,23`. The selected providers do pass the full check.

The [output analysis](Verification.md#portable-releases) remembers
at most 64 releases. It can prove longer arrays by tracking a repeated
block and the array length independently. For instance, 100 copies
of `[7,9]` followed by `[7]` have length 201. The words and length
together determine the result. The number of iterations alone would
be insufficient if a write could fail. The [sample-frame experiment](../experiments/quotas/sequences.py)
tests both reuse of an entire block and a partial final frame.

A failed prediction can mean the description was too weak. The linked
commands can still test the requested result.

## Combine resources across two providers

The [assembly client](../examples/stock/receipts.lor) imports a stock
library and a worker. From three boards and five chips it makes two kits.
On each success it asks the worker to record 17. Four credits pay for up
to four sends. The number of guaranteed sends depends on how much spare
room is available to the worker.

| Positions prepared | Portable steps | Portable cells | Calls spent across replacements |
| ---: | ---: | ---: | --- |
| 0 | 100 | 17 | 0–2 |
| 1 | 110 | 20 | 1–2 |
| 2 | 120 | 23 | 2 |
| 4 | 140 | 29 | 2 |

All four variants need one frame. The example prepares two positions
by pushing two placeholders, then trimming both. Starting a job preserves
the available room. A successful send leaves at least the previous room
less one. A refusal returns the original buffer. Stopping exposes the
remaining room, so restarting can use the same guarantee.

```sh
"$lorenz" portable examples/stock/receipts.lor --allow Boards=3,Chips=5,Calls=4 --suffix 17,17 --spends Boards=2,Chips=4,Calls=2
"$lorenz" require examples/stock/receipts.lor 85 1 --drops 17,17 --spends Boards=2,Chips=4,Calls=2
```

A replacement that writes zeros fails the worker's append promise.
A procedure could still drop an unrelated array and return a correct
log. The portable suffix fixes the last drop. The linked check covers
**all** drops in order. See the
[price calculation](Portable.md#send-one-receipt-per-kit) and the
[source proof](Lean.md#check-a-complete-client).

## What the guarantee covers

For a fixed resource name, add the balances in every live owner,
including the active arm of each choice and the contents of sealed
types. For each typed procedure and each invocation, the following
equation holds.

```text
input units = output units + sum of spend events
```

At the outer boundary the input becomes the declared grant and the
output becomes the recorded return. The [procedure](../Lorenz/Accounts.lean)
and [pool](../Lorenz/Ledger.lean) proofs use the actual interpreter. A pure edit also
preserves the number of owners of each name. Even an owner of zero units
cannot be fabricated from a saved word. [QuotaNames.lean](../Lorenz/QuotaNames.lean)
proves the receipt includes exactly the declared names. The
[portable analysis](../Lorenz/QuotaBounds.lean) subtracts the possible returned
amounts from the grant on each symbolic exit and takes the interval
covering all those outcomes. For `portable`, the estimate also rules
out refusals caused by insufficient storage. The checker intersects
both spending ranges. A request larger than its `upto` limit or a
payment larger than the balance can still fail. Use `explore` to see
how smaller pools change the possible payments.

There is also a [direct test for zero](../Lorenz/Effects.lean). Suppose a
loop writes `slots.balance` into an array, charges `Calls` on successful
writes and never spends or delegates a slot. Even if the checker loses
track of the array's length, it can prove `Slots=0`. Passing a sealed
job containing slots to a procedure counts as delegation. Its public
contract can still prove a refund.

See the [proof map](Verification.md#named-quotas)
and [experiments](../experiments/quotas/REPORT.md).

Quota names and amounts are application choices. `spend` records a debit
in Lorenz. It makes no system call, performs no billing, and cannot by itself
tie a payment to useful work. For that connection use a checked data
contract, an observed delivery or a stronger Lean law. A reusable slot
is a convention enforced here by a zero-spending proof. The language
provides sequential calls and explicit suspension, with no concurrent
scheduler or real-time guarantees.
