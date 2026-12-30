# Streams

A stream reads immutable arrays, emits words to one destination and optionally
returns a word. The declaration describes **one pure pass**. Its result depends
only on the reader snapshots and the word arguments. The caller can count the
planned words, reserve storage and repeat the pass on the same inputs.

```text
stream stuffFrame(mut array dst, array payload) returns word steps infer {
  let raw = 0;
  for x in payload {
    set raw = raw + 1;
    if x == 0 { emit dst 0; }
    emit dst x;
  }
  emit dst 0;
  emit dst 1;
  return raw;
}
```

Given `[42, 0, 7]`, the stream emits `[42, 0, 0, 7, 0, 1]` and returns
`3`. The empty input emits only `[0, 1]`. See `examples/framing.lor` for
the same declaration using a named state record and a pool call.

## Writing a stream

The signature takes one `mut array` first, then any `array` readers, then
any `word` parameters. Omit `returns word` for a stream with no result.
Use `steps infer` for a common size or [`budget infer`](#infer-prices-in-reader-lengths)
to keep separate lengths. Only a stream promising a word ends in a
`return expression;` at the top level. `steps at_most P` checks a ceiling
on one pass. To [publish stable prices](Modules.md#publishing-a-price)
for both work and output count, write `budget steps P width W`.
For example, the framing stream above fits `budget steps 12*n + 10 width 2*n + 2`.
A caller can limit its requested output allocation with `upto`.

- `let sum = seed;` introduces mutable local state. A record such as
  `state acc { sum = seed; count = 0; }` groups several words. Use
  `set acc.sum = acc.sum + x;` to update a field.
- `emit dst expression;` appends one word. Readers and parameters are
  immutable. The destination cannot appear in an expression or scan.
- `finish dst keep;` closes the segment since the preceding `finish` on
  this pass. A nonzero word keeps it. Zero discards the segment and lets
  later emissions reuse its space. The first segment starts at position
  zero. The stream keeps an unfinished final segment. The checkpoint
  belongs to the destination for the whole pass, including nested scans.
  It cannot change words in the caller's original array.
- `update dst[i] as old = old + 1 into hit;` changes a single word
  of the unfinished segment. The unsigned index counts from the start
  of **this pass**, even after a `finish`. See [pending output](#pending-output).
- `if index x = i in dst { ... }` reads one pending word. It takes
  the optional `else` arm on a miss. The destination still cannot be
  used as a general input array.
- Expressions use the shared unsigned 32-bit scalar language, including
  previously defined word helpers and `len(reader)`.
- `if condition { ... } else { ... }` takes the first branch on a nonzero
  word. The else block is optional. Chain tests with `else if`. Each
  extra test uses one block level, just like a nested `if`. Both
  branches are checked.
- Combine tests with `&` and `|`, as in `if (x == 1) & (len(a) > 3) { ... }`.
  Comparisons produce zero or one. Both sides are always evaluated and charged.
- `repeat min(count, 8) { emit dst x; }` takes a snapshot of an unsigned
  count. A change to `count` in the body only affects later loops.
  Zero skips the body. A literal also works, as in `repeat 4 { ... }`.
- `break;` leaves the innermost loop immediately, including a zip, merge
  or repeat. The next statement after that scan sees the current state
  and output checkpoint. Use `finish` explicitly to discard a segment.
  The stream result still comes from its final `return`.
- `for x in a { ... }` visits each word, in order. Consecutive scans
  concatenate results. Nested scans restart each inner reader.
- `for x in a, y in b { emit dst x + y; }` zips to the shorter length.
- `for x in a, y in b prefer x <= y as item { emit dst item; }` merges
  by comparing the two heads. Nonzero picks the left. Once a reader is
  exhausted, the other supplies the remaining words. The head names are
  visible only in the comparison. See `examples/merge.lor` or try
  [both traversals in WebAssembly](PluginScans.md#zip-or-merge-two-inputs).
- `if index x = i in table { emit dst x; } else { set misses = misses + 1; }`
  binds the word at the zero-based index in the success branch. An invalid
  index follows the else branch. See `examples/gather.lor` or the
  [compiled lookup example](PluginQueries.md#read-a-table-by-index).

New bindings last until the end of their block. Active bindings cannot be
shadowed. The parser allows 64 parameters after the destination, 16 block
levels including the stream body, 256 statements per block and 64 fields per
record.

## Pending output

A histogram can reserve its bins by emitting zeros. An update can then
change one bin for each key without rescanning the input.

```lorenz
stream histogram(mut array bins, array keys) steps infer {
  for x in keys { emit bins 0; }
  let hit = 0;
  for x in keys {
    update bins[x] as count = count + 1 into hit;
  }
}
```

The index expression runs once. A hit requires `mark ≤ index < size`,
where `mark` counts the words committed by `finish` and `size` is the
current number of words. A hit binds the old word for the replacement
expression only, writes the result back at the same index and sets
`hit` to one. A miss sets `hit` to zero without reading or writing
scratch or evaluating the replacement. The flag must be writable
state. The replacement can use its previous value. Each update costs
both expression prices plus five steps, including on a miss.

After emitting 7, committing it and emitting 11, only index 1 is
writable. Discarding that second segment leaves no writable word.
The next emission reuses index 1. The caller's existing destination
and the input readers remain inaccessible to updates.

Use `if index` to inspect the same unfinished segment. For example,
after emitting `5`, keeping it and then emitting `8`, this reads
the second word only if `i` is 1. The old word is in scope within
the success arm. The miss leaves `answer` unchanged.

```lorenz
let answer = 99;
if index x = i in dst { set answer = x; }
```

The [read proof](../Lorenz/Stream/RowAccess.lean) uses an update that
puts back the same word. A hit leaves the segment unchanged. A miss
cannot expose a committed word, a discarded word or an earlier request.

When the replacement simplifies to the old word, the Wasm compiler
[omits the store](../Lorenz/Plugin/Optimize.lean). The load, hit flag
and miss behavior stay the same. This saves five guest instructions on
a hit and leaves the source price unchanged. The
[table experiment](../experiments/review/grouping/README.md#reusing-pending-records-as-a-table)
measures the difference on payments and device reports.

For a record array, use [a named field](PluginRows.md) such as
`if index prior = i in dst.payee { ... }`. The index then counts records.

## Reading prices

To see which reader causes a term to grow, try
`lorenz growth examples/plugins/payout.lor payout --fixed batch 4 --at 10`.
It keeps the batch length fixed and varies the policy length. See
[growth and execution](Loan.md#growth-and-execution).

Let `n` bound every reader length. A sequence adds bounds and a branch
takes their maximum after charging its test. A scan costs one step to open.
Each visit adds one step for a single reader, two for a zip, or two plus
the comparison expression for a merge. At most `n` visits occur in a scan
or zip and at most `2*n` in a merge. Nested scans multiply visit bounds.
A `break` costs one step. No later statement in that visit or subsequent
visit of the same scan is executed. The structural ceiling still allows
the full scan.

A literal `repeat k` costs one step to enter and one per visit plus
the body. A computed count costs the expression plus two steps to save
it and open the loop. Each attempt costs two steps to advance and test
the private counter. A positive counter enters the body. A zero counter
exits. At the static limit the loop ends without a further attempt.

If every path through a repeat body ends in `break`, the checker
reserves at most one attempt. Zero still skips the body. A break
inside a nested loop cannot justify this reduction. The
[exit proof](../Lorenz/Stream/ExitWidth.lean) shows that shortening
the schedule preserves the exact charge and the entire stream state.

The [word bound](../Lorenz/ScalarBound.lean) proves a maximum number
of attempts. An unrestricted word can require 4,294,967,295. Write
`min(count, 8)` to explicitly limit the count to eight. To reject larger
counts, check that condition separately, as in the
[run-length decoder](../examples/plugins/unpack-repeat.lor).
The bound does not follow earlier tests on the word. For a pass over
every word of an array, `for x in a` charges its length directly.

For streams with several readers, `budget steps P width W` can express
either ceiling in the individual lengths. For example, the
[payout provider](../examples/plugins/summarize.lorlib) publishes

```text
budget steps 21*len(batch)*len(batch) + 10*len(batch)*len(policy)
             + 37*len(batch) + 27
       width len(batch)
```

Use nonnegative coefficients, addition, multiplication and parentheses.
Each ceiling can use named reader lengths or the common size terms
`n`, `bits(n)` and `min(n,K)`, separately. Here `K` is a natural literal. Only array readers are eligible. An ordinary scan charges
its own length and a merge charges the sum. A zip can price exactly
the visits to the shorter prefix using `min(len(a),len(b))`. The order
of the names makes no difference. This factor can occur in products
and sums, including nested scans. Only two reader lengths can occur
inside this minimum.

The term `bits(len(a))` is the number of binary digits in the reader
length, with zero digits for an empty reader. A [batch of interval
queries](PluginQueries.md#call-a-read-only-array-function) uses
`min(len(lows),len(highs))*bits(len(times))`. The number of visits
depends on the two query readers. The search depth depends on the
separate timestamp table.

A zip can still charge either reader alone. The checker tries paired
lengths and the two consistent choices of side across a body. It can
also prove that a published paired price fits a more generous one-sided
price. It can miss comparisons that require different projections within
one product. Fixing one reader at `k` gives `min(n,k)` in the growth
report, which eventually stays constant.

For a branch the checker takes the larger coefficient of
each product separately. This is conservative when the arms use
different readers. The checker also limits expansion work and can
decline a large expression.

`steps at_most P` checks a price locally. Only `budget` publishes it.
An open [plugin](Plugins.md#set-a-portable-price) can use actual lengths
at admission. A pool can use upper bounds on individual lengths when
[pricing a call](#pricing-a-call). A one-size library `price` query
uses the common ceiling obtained by replacing all lengths with `n`.

Use `call f(a, x, y) into count;` to apply a read-only loan function
to the whole reader `a` and two word arguments. Its return value
replaces the existing writable word `count`. The call charges the
argument expressions and one dispatch step, plus the published price
of `f` at `len(a)`. The [interval example](../examples/plugins/ranges.lorlib)
uses the result in the next emission.

A local write, return, emission or `finish` costs the expression price plus one.
A register equality or inequality with a literal takes one step. Other
conditionals add one to the expression price. A checked lookup
adds two. An emission contributes one to the width. All other primitives
contribute zero. An emission still counts when a later `finish` discards
it. The inferred width bounds the largest scratch prefix written. This
can exceed the final length, as in the [record filters](PluginFiles.md#filter-records-in-one-scan).

| Example | One pass, steps | Emitted words |
| --- | ---: | ---: |
| `stuffFrame` | `10*n + 9` | `2*n + 2` |
| `mergeSorted` | `14*n + 1` | `2*n` |
| `gather` | `8*n + 5` | `n` |

For framing, every visit costs at most 10 steps. Advancing costs 1, updating
the count costs 4, comparing against zero costs 1 including the branch, and
two emissions cost 4. Initialization, opening the scan, the two final words
and the return account for the remaining 9 steps.

### Infer prices in reader lengths

Write `budget infer` on a stream to ask for a price in the individual
reader lengths. The [gather example](../examples/plugins/gather.lor)
indexes a table once per request. Its check reports `6*len(indexes) + 7`
steps for the stream and `len(indexes)` scratch words. The plugin adds
four steps and the sizes of both inputs. With `upto (16128, 128)`
the full request costs 779 steps and 16,384 cells.

`steps infer` is unchanged. It uses the longest reader, so this same
request would need 96,779 steps and 32,384 cells. An inferred price
can change when the implementation changes. Use `budget steps P width W`
to pin it across implementations.

The [checker](../Lorenz/Stream/Budget.lean) tries work and width
independently. It sets every length to `n` and checks that the proposed
formula fits the original uniform price for every `n`. Monotonicity then
covers every input with lengths at most `n`. For example, a branch that
copies either of two readers needs at most `n` words. Adding both lengths
would allow `2*n`. In that case the checker keeps the uniform width.
It also falls back if analysis exceeds its work limit. A smaller source
grant can still require more guest instructions to evaluate the price.
Check `target` for the compiled limits.

### Writing only on exit

A scan may write only when it leaves the loop. For example, with
`cursor` initialized to zero for each requested position `i`,

```text
for value in table {
  if cursor == i { emit dst value; break; }
  set cursor = cursor + 1;
}
```

Every path reaching the next visit is silent. The checker can certify
one scratch word for this search, even if the table has thousands of
entries. A surrounding scan over `indexes` can publish `width len(indexes)`.
The [comparison](../experiments/review/lookup/README.md) fits this change
and an indexed replacement under the same one-page client budget.

For explicit widths, including zip and merge, the checker can try
[the exit proof](../Lorenz/Stream/ExitWidth.lean) when the usual estimate fails
on bodies up to 512 nodes. It counts every write before an exit, including
one later discarded by `finish`. An inner break only leaves the inner
scan. The full visit count still contributes to work. `price` reports
`width proof by break` and the original structural estimate.

With `budget infer`, the checker prefers the exit proof if it reduces
the width's order of growth and fits the original uniform bound at
every size. For this nested scan it can prove `n ≤ n*n`. For a single
scan it cannot replace `n` with `1` since the input could be empty.
`steps infer` keeps its existing uniform policy.

### When a repeat fits the input

A pass with a constant scratch bound `K` can sometimes use
`width min(n,K)`. For example, a caller may request any number of
copies, and this pass limits it by both the input length and seven.

```text
stream copies(mut array d, array a, word request)
    budget steps 100 width min(n,7) {
  let count = min(request, len(a));
  repeat min(count,7) { emit d request; }
}
```

The [checker](../Lorenz/Stream/BySize.lean) tracks words bounded by
the longest reader. A choice retains a fact only if it holds on both
paths. A scan can invalidate a fact by writing the word. The actual
repeat count is saved privately, so a later change to `count` cannot
extend the run. Each counted visit may use at most one more slot,
including writes that are later discarded. Sequential costs add and
branch costs take the greater value. For bodies up to 512 nodes the
checker tries to prove at most one slot per input word this way.

`price` reports `width proof by repeat count` on success. The saved
space can lower the **next** pass's work allowance too. The original
loop still pays for its scheduled probes. Unconstrained counts,
two writes in a visit or two consecutive emitting loops can defeat
the proof. The original width remains available in those cases.

### Saving capacity across visits

The [pair decoder](../examples/plugins/unpack.lor) reads a count, then
emits up to eight copies of the following word. Its structural estimate
allows eight writes at every visit. The tighter bound is four per visit.

```sh
.lake/build/bin/lorenz price examples/plugins/unpack.lor unpack 100
```

```text
stream unpack n=100 pass_steps=4809 width=400
width proof word=haveCount saved=[0, 4] per_visit=4 structural=800
```

The table gives the capacity already reserved when `haveCount` equals
zero or one. The count visit writes nothing and saves four slots. The
value visit spends those four plus its own four. The empty input starts
with no savings. Every visit must restore the invariant or pay for an
early exit. The final flush must fit even if the loop took zero visits.

For each possible transition from state `i` to `j`, the checker proves

```text
live_after + saved[j] <= live_before + saved[i] + rate
peak_after <= max(peak_before, live_before + saved[i] + rate)
```

The second check catches an oversized write even when `finish` later
erases it. These are the same peak and net quantities used by `Demand`.
[The proof](../Lorenz/Stream/Potential.lean) composes them across the
actual program. The table search is bounded and incomplete. It tries
up to eight control words separately, up to eight states each, in
blocks of up to 512 nodes. It can reason about simple tests on a
control word during an ordinary scan of the first reader. It takes no
credit for a potential rollback.

A second [proof for delayed output](../Lorenz/Stream/Prefix.lean)
uses intervals for the stream's local words during its first four
visits. For a two-word window that emits nothing until its third
visit, the final two writes are already funded. The checker considers
the final flush after zero, one, two and three visits separately.
From four visits onward it adds the structural cost of each further
visit and of the flush. `price` reports the first five bounds as
`prefix=[0, 1, 2, 3, 4]` in this example. It can apply to one ordinary
scan of any reader, in the absence of probes and breaks. Unknown
conditions merge both outcomes. Each expression gets at most 32
analysis steps and larger expressions may have an unknown value.

`steps infer` tries to improve the structural width. A published
`budget steps P width W` uses the structural proof when sufficient and
can use the tighter proof when necessary. A client still sees exactly
`W`. If the checker cannot prove the requested width, the declaration
fails. With `growth`, `expanded width` shows the structural estimate and
`proved width` reports the tighter estimate when found.

### Pricing a call

A call reserves space for the words the stream actually emits. Omit
`upto` to let the call grow with its input.

```v
call copyWords(dst, src) {
  left dst array;
} else {
  right dst array;
}
```

The [complete procedure](../lib/append.lorlib) publishes a
[size-dependent price](Portable.md#growth-from-input-size) using the
stream's public width. For this form the checker must recognize a
bound `a*n+b` on the output, with nonnegative integer coefficients.
The allocation still has to fit a 32-bit word. If the width is
nonlinear, or a larger message must be refused, specify `upto N`.
An explicit limit keeps the fixed reservation price.

For a fixed limit, a constant ceiling proved from the public width can
limit the cost of every call, even before considering particular inputs.
For example,

```v
stream once(mut array dst) budget steps 2 width 1 { emit dst 42; }
pool {
  array out;
  call once(out) upto 4096 {} else {}
  drop out;
}
```

This has the same price and local growth as `upto 1`. The portable
estimate is 12 steps, 4 cells and one frame. A call with `upto 0` still
rejects the planned word before reservation.

For a stream without readers, use the public width at `n = 0`.
With readers, the constant improvement requires a proof at every
length. A constant bound can also establish that the planner accepts
and that enough spare capacity guarantees delivery.

A caller can often do better with **known length bounds**. If it can
bound each reader, evaluate the published width at those bounds.
Charge the smaller of this number and `upto` on the reservation path.
The width covers even a discarded scratch prefix. A successful call
can reserve fewer words at run time. Each of the planning and writing
passes also uses the public step formula at its own reader bounds.
Aliased readers keep their separate argument positions.

For example, a stream that copies `src` with `width len(src)` can
reserve at most two words when the caller has pushed twice. In the
[append test](../tests/request_price.py), a procedure wraps this call
with `upto 4096`. The linked price is 40 steps and 12 cells, just as
with `upto 2`. Changing the source limit to two would refuse the
entire append on a three-word request. A caller missing the length
facts can still use the original limit. An imported procedure's portable
price continues to cover all providers of its public contract.

## What Lean checks

`Lorenz/Stream/Model.lean` lowers control to `Prog` with typed stream actions and
tests. `Lorenz/Stream/Sound.lean` proves `Func.peak_bounded` for scratch,
`Func.bounded` for the returned list and `Func.work_bounded` for the
selected path. For streams without `finish`, `Func.peak_eq` in
`Lorenz/Stream/Append.lean` proves the peak equals the final length.
These results hold whenever each reader has length at most `n`. The price
and width are monotone. `Formula.simplify_eval` proves that the simplification
used for display preserves the numeric value.

[The executable pass](../Lorenz/Stream/Fast.lean) and the fuel meter
skip inactive visits. `iter_stopped` proves that the remaining reference
iterations would leave the frame unchanged at zero cost.

These are abstract Lorenz charges. The interpreter stores pending output
in an array in delivery order. It materializes a list for the final
result and uses a lazy table for indexed reader lookups.
Its host runtime and memory are outside this model. Reservation, refusal
and the cost of running both passes belong to the caller.

## Delivery through a pool call

`Lorenz/Delivery.lean` checks the result of the full `Lorenz.Named.stream` command.
Let `w` be the actual planned length, `limit` the call's `upto` value
(or 2³²−1 when omitted) and `space` the free cells at entry. The call takes its delivery arm exactly
when all three conditions hold.

1. `w ≤ limit`.
2. `w < 2^32`, so the width round-trips through a word.
3. `b.required w ≤ space` for the original destination `b`.

The last threshold is zero when the append fits the existing backing block.
Otherwise it is the larger of the final length and double the old capacity.
The replacement must fit before the old block can be released.

`stream_delivery` proves that success returns the planned result word and
appends the planned list after the original data, in order. A rejection
by the planner or a failed reservation leaves the original destination
including its capacity intact. Both paths preserve the surrounding values.
These guarantees concern the result before either continuation runs. The
caller must separately fund the demand to admit execution.

`stream_progress_iff` gives the exact criterion above. For a guarantee
independent of contents, `stream_progress` substitutes the published width
at a bound on reader lengths. For example, when framing three words into an
empty destination, a limit of 8 and eight free cells guarantee delivery.
The payload `[42, 0, 7]` itself requires only six.

`streamLimit_trace` proves that tightening a call's limit preserves the
result, resource use and reservation events at every pool size, including
the shortfall on refusal.

Run the stream tests from the repository root with

```sh
lake build Lorenz.Stream Lorenz.Delivery
lake env lean --run tests/Stream.lean
```
