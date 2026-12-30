# Scan, repeat and combine arrays

Reuse an in-place codec, [stop early](#leave-a-scan-as-soon-as-the-decision-is-known),
[repeat an emission](#repeat-an-emission) or [combine two readers](#zip-or-merge-two-inputs).
The [stream guide](Stream.md) describes the source syntax.

Run the blocks in order from the root of the [download or checkout](../README.md).
Keep one shell open and use Node.js for host commands. Proofs, tests and
measurements are in the source checkout. See [plugin basics](Plugins.md)
for grants and [status codes](Plugins.md#read-the-receipt).

```sh
if [ -f ./lorenz ]; then
  l=./lorenz
else
  l=.lake/build/bin/lorenz
  [ -x "$l" ] || lake build lorenz
fi
dir=$(mktemp -d)
```

## Reuse an in-place scan on new data

The [codec library](../lib/codec.lorlib) replaces each sample with its
difference from the previous one. Supply the sample just before the batch
as a word. Arithmetic wraps at 32 bits. Here is the whole [client](../examples/plugins/delta-encode.lor).

```lorenz
use "../../lib/codec.lorlib";

plugin encode upto 8192 accept 1 publish with quota(Calls);
```

Each visit reads one input word and writes its final value to separate
scratch. The input stays intact. The loan returns no word, so `accept 1`
authorizes publication after a complete pass.

```sh
enc=examples/plugins/delta-encode.lor
dec=examples/plugins/delta-decode.lor
for op in encode decode roundtrip; do
  "$l" compile "examples/plugins/delta-$op.lor" "$dir/$op.wasm" --pages 1
done
"$l" trace "$enc" --wasm "$dir/encode.wasm" 4294967295,0,5,2 51 8 1 1 1
"$l" trace "$dec" --wasm "$dir/decode.wasm" 4294967294,1,5,4294967293 43 8 1 1 1
node tools/plugin.mjs "$dir/roundtrip.wasm" 4294967295,0,5,2 92 12 1 1 1 1
```

The first call sends `[4294967294,1,5,4294967293]`. Both others send
`[4294967295,0,5,2]`. Pass the same seed twice to the
[combined client](../examples/plugins/delta-roundtrip.lor).
Increasing the second seed by one adds one to every restored word modulo 2³².

| Operation on `n` words | Steps | Cells | Maximum `n` in one page |
| --- | ---: | ---: | ---: |
| Encode | `11*n + 7` | `2*n` | 8,192 |
| Decode | `9*n + 7` | `2*n` | 8,192 |
| Both, one publication | `20*n + 12` | `3*n` | 5,461 |

Each needs one frame and one call credit for publication. The [translation](../Lorenz/Loan/Adapter.lean)
keeps the loan's public price and adds two steps per emitted word.
The table includes acceptance and dispatch. [Lean checks](../Proofs/Delta.lean)
the inverse transformations for every input and seed. The [byte proof](../Proofs/DeltaBytes.lean)
covers the 426-byte combined module, including denial and refusal.

Use a `fn` with a single mutable array, optional word arguments, no
return word and one complete forward `for item in array`. The body can
assign words and branch on word expressions. Early exit would leave
a suffix in place without sending it. The adapter rejects early exits,
indexed access, nested scans and calls, including `encodeTwice`.

## Leave a scan as soon as the decision is known

The [readings validator](../examples/plugins/readings.lor) stops on
the first decrease or range violation. The [distinct filter](../examples/plugins/distinct.lor)
ends the inner search at its first match and continues the outer scan.
Each `break;` becomes a single `br` to the nearest enclosing scan exit.
The certifier checks that label, including any intervening conditionals.
The instruction ceiling charges a path for later statements and the
back edge only when it can reach them.

```sh
"$l" trace examples/plugins/readings.lor 1,2,3 114 6 1 1 2 6
"$l" trace examples/plugins/distinct.lor 5,9,5,0,9 449 10 1 1
```

The first call rejects after one load. The second publishes `[5,9,0]`.
The admission check still reserves for the whole input before reading
it. See the [load and instruction counts](../experiments/review/break/README.md)
on valid, invalid and repeated inputs.

## Reserve space for count and value pairs

[Unpack](../examples/plugins/unpack.lor) expands each pair into one
through eight copies. An invalid count or an unfinished pair prevents
publication. Each count visit [saves four slots](Stream.md#saving-capacity-across-visits)
for the value visit. The host supplies `n` input cells and `4*n` scratch
cells. The limit of 3,276 words fits one Wasm page.

```sh
unpack=examples/plugins/unpack.lor
"$l" price "$unpack" unpack 2
"$l" compile "$unpack" "$dir/unpack.wasm" --pages 1
node tools/plugin.mjs "$dir/unpack.wasm" 8,17 109 10 1 1
node tools/plugin.mjs "$dir/unpack.wasm" 8,17 109 9 1 1
```

The first call publishes eight copies of 17, using every reserved
cell. The second is denied before reading the count. See the
[trial replay](../experiments/review/WIDTH.md) for provider changes.

## Repeat an emission

The [counted decoder](../examples/plugins/unpack-repeat.lor) replaces
eight emission sites with `repeat min(count, 8) { emit out x; }`.
It validates the count before reading the following value. One pass
now costs at most `41*n + 9` steps, with the same `4*n` scratch bound.
The [source proof](../Proofs/Unpack.lean) characterizes all successful
decodings and the prefix left in scratch on malformed input. The
[deployment proof](../Proofs/UnpackBytes.lean) covers the 319-byte
module through 3,276 input words. It checks the same publication
condition with every guest memory access watched, including partial
writes before a refusal.

```sh
rle=examples/plugins/unpack-repeat.lor
"$l" compile "$rle" "$dir/count.wasm" --pages 1
node tools/plugin.mjs "$dir/count.wasm" 8,17 95 10 1 1
node tools/plugin.mjs "$dir/count.wasm" 9,17 95 10 1 1
"$l" compile examples/plugins/varint.lor "$dir/varint.wasm" --pages 1
node tools/plugin.mjs "$dir/varint.wasm" 624485 77 6 1 1
```

Eight copies of 17 are published. A count of nine fails validation
and leaves the credit intact. The [unsigned encoder](../examples/plugins/varint.lor)
uses a literal count of four and an early break. It sends the ULEB128
bytes `[229,142,38]`. The [comparison](../experiments/repeat/README.md)
measures module size, source prices and guest instructions separately.

## Visit a prefix or read backwards

The [recent readings client](../examples/plugins/recent.lor) offers
the newest readings first. On a five-word history a request for
three readings loads only the last three, in reverse order.

```lorenz
for x in reverse history limit count {
  emit dst x;
}
```

```sh
recent=examples/plugins/recent.lor
"$l" compile "$recent" "$dir/recent.wasm" --pages 1
"$l" certify "$recent" "$dir/recent.wasm" --lengths 5 --request-ops 224
node tools/plugin.mjs "$dir/recent.wasm" 7,9,43,4294967295,3 70 10 1 1 3
```

This offers `[3,4294967295,43]`. Use `for x in history limit count`
to start at the beginning. Drop `limit count` to read the whole
history. The unsigned limit is evaluated once at entry. Values
larger than the length visit every word and zero visits none.
Each `break` stops the innermost loop. These modifiers apply to one
reader. Zip and merge still have their own stopping rules.

## Count only possible visits

A stream can write `repeat min(count, len(history))`. It takes a
snapshot of the count. Changing `count` in the body cannot extend the
scan. When the checker proves that the snapshot is bounded by a reader
length, `steps infer` can charge for the input size even without a
literal cap. Both arms of a branch must preserve the bound. An
unconstrained reassignment before the snapshot loses that fact.

For a body costing at most `b` steps per visit, a maximum reader
length `n` and a static limit `k`, the [scan proof](../Lorenz/Stream/Countdown.lean)
charges at most

```text
1 + b * min(n, k) + 2 * min(n + 1, k)
```

The first step enters the loop. A dynamic attempt spends two steps
to advance and check the counter. A short scan can make one last
attempt at zero. Reaching `k` leaves no attempt for that test.
Evaluating and saving the count is separate. A literal repeat has
no counter.

The [inference rule](../Lorenz/Stream/ScanCost.lean) currently needs a
constant cost bound for the repeated body. It keeps the structural
price when the proof fails. A declared `budget steps` can still use
that price. Pin the budget if the exact admission threshold matters
across builds. A changed inferred price also changes the Wasm gate.

### Repeat once per complete record

If the count is a reader length divided by a positive word literal,
the [checker](../Lorenz/Stream/RepeatRows.lean) can use the number of
complete records directly. This also works inside another scan and
as either side of `min`, as in `repeat min(request, len(batch) / 3)`.
The other operand is still sampled once. A tighter literal limit or
an unconditional exit on the first visit keeps its smaller count.

```v
stream single(mut array dst, array batch) returns word steps infer {
  repeat len(batch) / 3 { emit dst 7; }
  return 1;
}
plugin single upto 512 publish with quota(Calls);
```

The grant is `3*rows(n,3) + 7` steps and `n + rows(n,3)` cells.
Six words need 13 steps and eight cells. A seventh word adds a cell
and leaves the output unchanged. Use a [record reader](PluginRows.md)
when a trailing fragment should invalidate the request.

A previously published price can rely on the finite word countdown.
If the record price fails that contract, the checker tries the original
countdown and checks both steps and width again.

## Zip or merge two inputs

The [interleaver](../examples/plugins/interleave.lor) reads a pair of
samples at a time. It computes the shorter length once and never reads
an unpaired sample. The [merge client](../examples/plugins/merge.lor)
uses the unchanged [library](../lib/merge.lorlib). It compares the two
current heads, takes the left on ties and drains the remaining reader
when the other ends. Use ascending unsigned inputs for ascending output.

```sh
"$l" compile examples/plugins/interleave.lor "$dir/stereo.wasm" --pages 1 --ops 160000
node tools/plugin.mjs "$dir/stereo.wasm" 1,5,8 --reader 2,5 25 11 1 1
"$l" compile examples/plugins/merge.lor "$dir/merge.wasm" --pages 1 --ops 390000
node tools/plugin.mjs "$dir/merge.wasm" 1,5,8 --reader 2,5 49 11 1 1
```

The two calls publish `[1,2,5,5]` and `[1,2,5,5,8]` respectively.
Both clients use `accept 1` because neither stream returns a validity
word. The [merge theorem](../Proofs/MergePlugin.lean) identifies exactly
when the submitted binary calls the host and proves the proposed words
equal Lean's `List.merge` even if the host refuses.

For input lengths `a` and `b`, the compiler bounds visits by `min(a,b)`
for zip and `a+b` for merge. The examples above reserve source budgets
using `max(a,b)`. A [second client](../examples/plugins/interleave-lengths.lor)
of the [same provider](../examples/plugins/interleave.lorlib) prices
only complete pairs with `min(len(left),len(right))`.

```sh
paired=examples/plugins/interleave-lengths.lor
"$l" compile "$paired" "$dir/paired.wasm" --pages 1
"$l" certify "$paired" "$dir/paired.wasm" --lengths 1,4096
node tools/plugin.mjs "$dir/paired.wasm" 1,5,8 --reader 2,5 19 9 1 1
"$l" growth "$paired" interleave --fixed right 2 --at 1000
```

For lengths 1 and 4,096, the grant falls from 24,583 steps to 13
and from 12,289 cells to 4,099. Every input word still needs storage.
The paired gate adds 25 bytes and ten guest instructions. Its width
stops growing when either side is fixed. The
[comparison](../experiments/traversal/README.md) includes both prices
and a replacement merge provider that charges by the sum.
