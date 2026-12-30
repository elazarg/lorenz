# Named programs

A program can borrow storage for a calculation, transfer responsibility for
an unfinished write, and specify the result it must deliver. From
the repository root, run this example after `lake build`.

```sh
lorenz=.lake/build/bin/lorenz
"$lorenz" check examples/telemetry.lor
"$lorenz" trace examples/telemetry.lor
"$lorenz" relink examples/telemetry.lor examples/lib/record.lorlib examples/lib/record-compact.lorlib
```

The [client](../examples/telemetry.lor) keeps nonzero samples and records any
missed writes. Its header commits to the full drop history for every pool
with at least 13 cells. The first implementation takes 71 steps and two frames. The compact
provider inlines a private helper and takes 65 steps and one frame.

```v
use "lib/record.lorlib";

pool steps 71 cells 13 frames 2 delivers ([4,0,8,15], [4,8,15], [4,0]) {
  array samples;
  push samples 4;
  push samples 0;
  push samples 8;
  push samples 15;
  array log;
  word misses = 0;
  for x in samples upto 4 {
    if x { call record(log, misses, x); }
  }
  drop samples;
  array report;
  if read first = log[0] { push report first; } else { push report 0; }
  push report misses;
  drop log;
  drop report;
  drop misses;
}
```

## Questions you can ask

Use `pool { ... }` to start without a declared budget. A header gives
`steps S cells C frames F`. Choose at most one ordered array claim.

* `publishes ([17], [23])` requires exactly two public results. Use
  `publish a;` in the pool to release an array and return its words.
  Private drops do not count. A procedure cannot publish. See the
  [two receipts](../examples/quotas/results.lor) and
  [provider replacement example](Quotas.md#which-drops-count).
* `delivers ([17], [23])` observes **all** arrays released by `drop`
  or `publish`, including empty arrays and private temporaries.

`publishes ()` means no public results. `publishes ([])` means one empty
result. Neither form inspects capacity. Both `drop` and `publish` consume
the array and return its storage at the same cost. Append a saved word to
an array to publish it.

A [quota grant](Quotas.md) gives a pool an initial owner. Use
`pool with (quota(Calls) q = 5) { ... }`, or add the grant list after a
budget and its optional delivery clauses. A budget can include
`spends (Calls = 1)` or `spends (Calls = 1..2)` after the optional array claim.
The pool must return the grant owner under its original name. Lorenz settles
its final balance.
On a pool command, `--allow Calls=5` permits up to five calls and
excludes every unlisted name. Use `--allow -` to forbid all grants.
Omitting the option accepts the amounts specified by the pool.
See [caller allowances](Quotas.md#who-chooses-the-grant).

| Command after `lorenz` | Question |
|---|---|
| `check FILE` | What unconditional budget covers every branch? Does the declared header also hold? |
| `check FILE S C F` | Does the unconditional estimate fit these limits? |
| [`portable FILE [S C F]`](Modules.md#portable-admission) | Does the budget guarantee admission through conforming procedure changes? A bare pool yields an estimate. |
| `portable FILE --header` | Do all conforming procedure providers satisfy the declared budget, array claim and spending bounds? |
| [`next FILE TYPE N`](Resumption.md) | What do resume and cancel require for a handle of size N? |
| `price FILE NAME N` | What does this library definition cost at size N? |
| `run FILE S C F` | Does this one run pass every gate? |
| `trace FILE S C F` | What was reserved, refused, spent, returned or dropped? |
| `funding FILE C` | What are the exact minimum draw and the [peak and net per quota](Quotas.md#peak-and-net) at this size? |
| `explore FILE C` | Where do the price and results change, and what minimum draw and depth cover every size from C up? |
| `verify FILE S C F` | Do these steps and frames work for every pool with at least C cells? |
| `require FILE S F` | What is the least cell threshold guaranteeing admission at all larger sizes? |
| `compare LEFT RIGHT C` | Given enough steps and frames, do both programs agree on releases, publications and spending for every size from C up? |
| `check NEW --against OLD` | Does the replacement preserve signatures, public observations, ceilings, word formulas and procedure promises? |
| `relink CLIENT OLD NEW` | After that check, does the original client with this replacement still satisfy its header? |

`check` and `relink` enforce the header. Without explicit numbers, `run`,
`trace` and `verify` also enforce it. Give those commands explicit numbers
to investigate a failing header. `funding` uses the given cell count or
the declared one and computes the whole draw independently. `require`,
`explore` and `compare` answer their own queries even when the header
fails. `price` inspects library definitions independently of the pool. A leading `draw D;` inside a budgeted pool selects a smaller
step allowance. A zero-slot field and imports immediately inside the
opening brace are accepted for compatibility with earlier Lorenz pools.

For `verify` or `require`, append one comma-separated list to require
a prefix of the first array dropped. On `verify`, `require` or `portable`,
use `--published` followed by one list per result to check the public
sequence. Use `--drops` for the entire release history. Use `--suffix` with one or more lists for the
[final arrays](Quotas.md#which-drops-count), allowing earlier releases.
The argument `-` means an empty array.
Use `--spends Calls=1,Slots=0` with any form or on its
own. A closed range like `--spends Calls=1..2,Slots=0` allows either
one or two calls and requires zero slots spent. With no observation,
either command checks admission only. The same spending option on
`portable` requires these bounds for every conforming procedure provider.

```sh
"$lorenz" explore examples/ingest.lor 7
"$lorenz" require examples/ingest.lor 56 2
"$lorenz" require examples/ingest.lor 56 2 --drops 99 - 11,23,31
"$lorenz" require examples/ingest.lor 50 2
```

| Cells | Minimum draw | Delivered sample 31 | Pending IDs |
|---|---|---|---|
| 7–8 | 49 | No | 42 |
| 9–10 | 56 | Yes, on retry | None |
| 11 and up | 46 | Yes, first try | None |

The three thresholds are **7**, **9** and **11**. A test at eight
cells alone would miss the more expensive retry. The checker advances
by the smallest shortfall among refused reservations. A refusal-free
run covers the entire remaining range. If 4,096 jumps or the [work allowance](Prices.md#checker-limits) do not establish
the tail, the answer is inconclusive. A completed table can also show
that no amount of storage guarantees a particular goal.

[Profile.funding_iff](../Lorenz/Profile.lean) proves the exact minimum uniform
draw and frame count, including the case where storage is insufficient.
[Profile.least_storage](../Lorenz/Require.lean) proves both directions of the
threshold test. [Profile.same_outputs and changed_outputs](../Lorenz/Profile.lean)
cover comparisons and counterexamples. `compare` requires that each side
has enough cells throughout. It reports the two minimum budgets separately.
The [header theorem](../Lorenz/Claims.lean) includes completion, delivery, return
of all cells and frames, and the final step balance.

## Writing a pool or a procedure

After imports and an optional export list, declare linear types, then
functions and streams, then procedures and finally the pool. Each call
resolves to an earlier definition. A procedure owns its incoming arrays,
saved words, quotas and pending writes. Passing the same owner twice fails. A
raw `word` argument is a copy and disappears when the procedure returns.
Arguments can include expressions such as `len(a) + 3`.

```v
proc record(array dst, saved misses, word sample) {
  issue dst 1;
  match dst {
    left  { fill dst sample; }
    right { set misses = misses + 1; }
  }
}
```

Omit `returns` to return every owner in parameter order under the same
name. Otherwise write a list such as `returns (array data, saved total)`.
Pass word expressions directly in all call positions. The callee
signature identifies the word arguments. In `call f(a, word(7));` the
expression `word(7)` calls a helper named `word`.

A call such as `call f(a, 8) as (out, count);` names the results explicitly.
Without `as`, returned parameters keep their caller names. New results
take their declared names. A result cannot overwrite another live owner.

| Form | Effect |
|---|---|
| `array a;`, `word w = e;` | Allocate an empty array or a one-cell saved word. |
| [`if split q e as part { ... } else { ... }`](Quotas.md) | On success, bind the exact share as `part` and the remainder as `q`. On refusal keep `q`. |
| `split q e;` | Keep the choice of a pair or the original owner under `q`. |
| `merge part into q;`, `spend part;` | Return the share to a matching quota or spend its entire balance. |
| `set w = e;` | Update a live word. Arithmetic wraps at 32 bits. |
| `push a e;`, `trim a;` | Append, or discard the last element if present. A push must be funded. |
| `if read x = a[i] { ... } else { ... }` | Bind a local word on a valid read. An invalid index takes the other arm. |
| `if pop x = a { ... } else { ... }` | Remove and bind the last word, or take the empty arm. Zero is a valid result. |
| [`resume(job, ...);`, `cancel(job);`](Resumption.md) | Consume a suspended handle using its declared method. The result can include a new handle. |
| `if fits resume job steps S cells C frames F { ... } else { ... }` | Compare the handle's next public price to three limits. Both arms keep the handle. Use `fits cancel` to test cancellation. |
| `if e { ... } else { ... }` | Test a nonzero word. Both arms must agree on live names and types. |
| `repeat N { ... }` | Execute N times and restore the owner types after each iteration. |
| `for x in a upto N { ... }` | Probe N positions. The body runs for each existing word in that prefix. It gets a copy of the word and cannot access the borrowed array. |
| `call f(dst, src) { ... } else { ... }` | Append a [stream](Stream.md#pricing-a-call) using its public width. Add `upto N` before the braces to set a fixed limit. |
| `issue a e upto N;` | Turn a into `(pending \| array)`. A successful ticket or the original array must be handled. |
| `reserve a e upto N { ... } else { ... }` | Both arms must return `a` as an array. Other live outputs must agree, as in `match`. See [payment on success](Quotas.md#pay-for-a-write). |
| `fill a e;`, `cancel a;` | Write the reserved number of copies, or return the array with its spare capacity intact. |
| `pack a b as p;`, `unpack p as a b;` | Move two owners into or out of a pair. |
| `left a T;`, `right a T;` | Inject a into a choice with T as the type of the other arm. |
| `match a { left { ... } right { ... } }` | Select the active arm and bind its payload under the original name. |
| `drop a;` | Release an array or saved word. The pool must close every owner except its returned grants. |

Anywhere a command accepts an `else` block, `else if` can start another
conditional. A successful `if read`, `if pop` or `if split` introduces
names only in its own arm. A chain must agree on live outputs just like
a nested conditional.

`len(a)` counts initialized words. `a.spare` reads the unused capacity of
an array, `a.width` reads a pending ticket's obligation and `q.balance` reads a quota. A call saves
its destination's entry spare count across planning and writing. A
reservation with a literal width may omit `upto`. A computed width above
its limit takes the refusal branch before allocation, after expression
evaluation. A storage refusal pays the reservation charge and preserves
the entire input array. A failed mandatory gate prevents admission.

The checker can use a proved bound on the requested word when pricing
`reserve` and `issue`. A choice between counts 1 and 4 can therefore
cost the same as `upto 4` even with a written limit of 4,096. The limit
in the running program stays unchanged. Cancelling a reservation may
still leave a larger backing block. The [regression tests](../tests/request_price.py)
check that the charge covers that capacity and both forms of refusal.

To return a choice, build its payload and then name the type of the *other*
arm. This complete procedure takes a fee or gives both owners back.

```v
export Slot, reserve_slot;

linear Slot = (array, quota(Uses));

proc reserve_slot(array xs, quota(Uses) q)
    returns ((Slot | (array, quota(Uses))) out) {
  if split q 1 as fee {
    spend fee;
    pack xs q as out;
    seal out as Slot;
    left out (array, quota(Uses));
  } else {
    pack xs q as out;
    right out Slot;
  }
}
```

A packed pair becomes a `Slot` only after `seal`. A call that renames its
results needs parentheses, as in `call f(a) as (b);`.

## Private representations

A library can write `linear Ticket = pending;` and publish `Ticket` in
its export list. The defining module alone can use `seal log as Ticket;`
and `open log;`. The representation may itself contain products or choices.
Sealing preserves physical storage, pending credits and potential. A
replacement must currently use the same named representation. The
[ticket library](../examples/lib/ticket.lorlib) and [its client](../examples/ticket.lor)
show how to transfer the obligation without exposing a fill operation.
[Prepare](../examples/prepare.lor) uses a computed request, reads the granted
width inside the library, cancels the ticket and reuses the spare space.
Its contract proves that either exit preserves all initialized words.
On success it recovers at least the requested width and at least the old
spare capacity. The [booking provider](../examples/lib/booking.lorlib)
publishes the width, initialized prefix, prefix length and pre-fill spare
on its sealed ticket.

To let clients reason about that space, declare
`linear Ticket = pending measure room = width;`. A procedure returning
`(Ticket | array) a` can promise `ensures a.left.room >= n` on success.
Use `==` for an exact amount or `<=` for a ceiling. Add `ensures a.left`
to require success on every call. Use `ensures a.right.contents == a.contents`
to require the original words in order on refusal. See
[procedure postconditions](Postconditions.md) for a checked retry that
uses spare capacity after cancellation.

## Procedure ceilings

Use `interface` on a library to inspect its public contracts. See the
[portable pricing worksheet](Portable.md) for a worked example. Inference
uses the public ceiling at every nested procedure call. A procedure
may also publish a checked ceiling after its signature, as in
[record.lorlib](../examples/lib/record.lorlib).

```v
budget steps s + 10 cells 2*s + 3 frames 2 growth 1
```

Here `s` bounds the total logical input length, counting reserved slots
immediately. The variable `n` in a step polynomial is `s + growth`.
The price includes dispatch. The initial `s` covers potential and the
`2*s` cell term allows for overlapping allocations. The numbers bound
extra demand above entry. Growth bounds the increase in logical size.
Use a polynomial in `n` and `bits(n)` after `steps s +`. The other three
ceilings here are nonnegative integers. A procedure can also infer
[growth from input size](Portable.md#growth-from-input-size) for an
append, including its work and storage. `price` prints the published ceiling
and, for small enough bodies, a second estimate for the linked code. See
[Procedure.billed and replaces_sound](../Lorenz/Provider.lean).

To publish the inferred price of [`appendAll`](../lib/append.lorlib)
explicitly, put this budget before its `ensures` clauses.

```v
budget steps s + 3*w + 6*n + 6 cells 2*s + 3*w + 0 frames 2
    growth w where w = min(4294967295,s)
```

The line after the comma can be `s` or `R*s + K` for nonnegative
integers `R` and `K`. The constant term defaults to zero. Use
`growth w + G` to add a fixed allowance of `G` more slots. Include
`3*w +` in both prices. The checker verifies both the fixed and
variable parts against the implementation.

The named frontend accepts 128 live fields, 64 fields per signature list,
32 nested block levels and 512 commands per block. A counted loop, visit
or reservation may specify at most 4,096 iterations or slots. The compiler
limits local operations and directly requested slots to 16,384 each per
pool or procedure, expanding counted visits. Stream calls without a
literal limit add their proved width to the price at the current size.
A procedure call reuses its
checked summary. Its arguments count locally. Its full growth and price
are included in the caller's bounds. Both arms are checked, even inside a
zero-iteration loop.
See [modules](Modules.md), [word helpers](Scalar.md), [array loans](Loan.md)
and [streams](Stream.md) for their individual rules and limits.
