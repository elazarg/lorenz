# Lorenz libraries

Each `.lorlib` is ordinary Lorenz source. Its first line lists the public names.
Use a path relative to the client. All 16 modules can be imported together.
They export 19 fixed-length functions, seven streams and six owning
procedures, plus the opaque `Stack` type.

## Sort and search

Save this client as `find.lor` at the project root.

```v
use "lib/selection-sort.lorlib";
use "lib/search.lorlib";

pool {
  array values;
  push values 7;
  push values 1;
  push values 7;
  call selectionSort(values);

  word position = 0;
  call bisect_left(values, 7) into position;
  array result;
  push result position;
  drop position;
  drop values;
  drop result;
}
```

```sh
lorenz=./lorenz
[ -x "$lorenz" ] || lorenz=.lake/build/bin/lorenz
"$lorenz" check lib/search.lorlib
"$lorenz" price lib/search.lorlib bisect_left 3
"$lorenz" verify find.lor 189 8 1 --drops 1,7,7 1
```

The search has a 14-step body ceiling for three words. The last command
verifies the entire program, including dispatch and cleanup, in 189 steps
and one frame for every pool of at least eight cells. The sorted array
is `[1,7,7]` and the first 7 is at index 1.

## Fixed-length arrays

Here `n` bounds every array argument and `b = bits(n)` is its binary digit
count, with `bits(0) = 0`. These are [body step ceilings](../docs/Loan.md#prices-and-guarantees).
Add the caller's argument expressions, dispatch and frame. A mutable array
cannot alias a reader. Two readers can share an array. All five search
operations and `leaf_path_sum` accept a read-only first array. Their
signatures preserve the caller's knowledge of its contents. Forest
lookups may compress a path, so they still require write access.

| Module | Public operations | Body steps in the same order |
| --- | --- | --- |
| [codec](codec.lorlib) | `encode`, `decode`, `encodeTwice`, `decodeTwice` | `9n+1`, `7n+1`, `18n+6`, `14n+6` |
| [selection-sort](selection-sort.lorlib) | `selectionSort` | `28n²+15n+11` |
| [search](search.lorlib) | `bisect_left`, `bisect_right`, `closed_interval_count`, `contains_key`, `has_exactly` | `4b+6`, `4b+6`, `8b+29`, `8b+24`, `8b+38` |
| [heap](heap.lorlib) | `smallest`, `largest`, `leaf_path_sum` | `(66b+26)n+3`, `(66b+26)n+3`, `13b+7` |
| [forest](forest.lorlib) | `forest_init`, `forest_find`, `forest_union`, `forest_connected` | `3n+1`, `28b+17`, `56b+96`, `56b+70` |
| [distance](distance.lorlib) | `editDistance` | `23n²+23n+27` |
| [matrix](matrix.lorlib) | `multiplySquare` | `31n²+37n+15` |

- **Codec.** Supply the preceding sample for adjacent differences. The
  double transforms use a zero baseline. Arithmetic wraps at 32 bits.
  The single passes also [run on new inputs](../docs/PluginScans.md#reuse-an-in-place-scan-on-new-data)
  from the command line or a WebAssembly host.
- **Sort and search.** Sort unsigned words in ascending order before
  searching. For exact counts, keep the length below 2³². The two bisections
  give the first index at or above the key and the first strictly above it.
- **Heap.** Initialize the destination with one sentinel per requested
  result. Use 4294967295 for the smallest values in ascending order or
  zero for the largest in descending order. Unfilled slots retain sentinels.
- **Forest.** Initialize up to 2³¹ vertices once. Keep the length fixed
  and update the array only through the forest operations. Invalid finds
  return 4294967295.
- **Distance.** Supply a scratch row at least one word longer than the
  pattern. Mode zero compares entire sequences. Other modes minimize over
  text substrings. A short row returns 4294967295 without writing.
- **Matrix.** Use row-major square matrices, width 1 through 65536.
  Products and sums wrap at 32 bits. Each output cell is written only
  when all inputs for its dot product exist. A short reader can therefore
  leave a partially updated destination.

## Append a whole array

[`appendAll(dst, src)`](append.lorlib) returns the source unchanged.
The [public contract](../docs/Postconditions.md#joining-arrays)
requires the left result to contain the old destination followed by
every source word. When those words fit the destination's spare
capacity and the stream's 32-bit width, a funded call must go left.
A right result owns the original destination,
including its spare capacity. Try the
[client](../examples/append.lor) with one cell less than it needs and
then with enough space.

```sh
"$lorenz" price lib/append.lorlib appendAll 3
"$lorenz" trace examples/append.lor 26 7 2
"$lorenz" trace examples/append.lor 35 8 2
"$lorenz" verify examples/append.lor 35 8 2 --published 17,7,42
```

At seven cells the caller publishes the original source `[7,42]`.
At eight and above it publishes `[17,7,42]`. The procedure's
[public price](../docs/Portable.md#growth-from-input-size) scales
with the total length of the two arrays.

In the source checkout, [the Lean proof](../Proofs/Append.lean)
shows exactly when the operation succeeds. The source length must fit
in a 32-bit word. If the destination has enough spare capacity, no
extra cells are needed. Otherwise the caller must afford the new
allocation while the old one is still live. A replacement that proves
the same law preserves that cutoff and both returned owners.

## Sorted insertion

[insert](insert.lorlib) exports `insort_right`. It takes ownership of an
ascending array and a word. The left exit returns the extended array
with the value inserted after its equals. A caller with at least one
spare slot is guaranteed the left exit. Success adds exactly one
initialized word and leaves at least the old spare minus one. Refusal
preserves both measures and every initialized word in order. The Lorenz clauses
leave sortedness open. A [Lean proof](../docs/Refinement.md) verifies
the exact insertion and the storage needed for success against this file.
For input length `s`, the public contract includes
dispatch and allows `12s+23` steps, `2s+3` extra cells, two frames and
growth of one word. See the [client](../examples/insert.lor) and
[boundary tests](../tests/insert.py).

## Stacks

[stack](stack.lorlib) seals an array and exposes two measures, `depth`
and `room`, plus the sequence `items`. The top is the last initialized word. The following published
ceilings include dispatch and use one frame. Here `s` bounds the depth on
entry. A caller-supplied `saved` word has logical size zero.

| Operation | On return | Steps | Extra cells |
| --- | --- | --- | --- |
| `asStack`, `stackItems` | Transfer the allocation with both measures and all items unchanged | `s+1` | `2s` |
| `stackPush` | Left adds one word. Right preserves depth, room and items. One spare slot guarantees left. | `s+7` | `2s+3` |
| `stackPop` | Left removes one word and frees one slot. An empty stack takes the right exit. | `s+8` | `2s` |

The [exchange client](../examples/lib/stack-replace.lorlib) uses the slot
freed by a pop to guarantee the next push. It proves exact depth on
either exit and unchanged items on the right using only the public
contract of `Stack`.
The [pool](../examples/stack.lor) replaces 8 with 31 and reports the
previous top. Four cells cover the full stack and the caller's saved word
during the exchange.

The [Lean laws](../Proofs/Stack.lean) relate the saved word to the
public `items` sequence. They prove that a pop after a successful push
returns the word just pushed and restores the original items.

```sh
"$lorenz" check examples/lib/stack-replace.lorlib
"$lorenz" check examples/stack.lor
"$lorenz" portable examples/stack.lor 42 14 2
```

The linked pool delivers `[4,31]` and `[8]` in 35 steps and two frames
with any allowance of at least four cells. The portable estimate covers
admission under replacement. See the [contract derivation](../docs/Postconditions.md#reusing-a-slot)
and [provider and value tests](../tests/stack.py).

## Append streams

Here `n` bounds the reader lengths. The [stream contract](../docs/Stream.md)
prices one pass. Successful appends run two passes and pay for reservation.
If the planned output exceeds `upto` or the reservation fails, the
destination keeps its previous contents and capacity.

| Module | Operation | Pass steps | Maximum appended words |
| --- | --- | --- | --- |
| [paths](paths.lorlib) | `keepPaths` keeps nonempty NUL-terminated names with a specified four-byte suffix | `25n+13` | `n` |
| [varint](varint.lorlib) | `varint` emits unsigned LEB128, one byte per word | `70n+1` | `5n` |
| [varint](varint.lorlib) | `unvarint` checks canonical groups and rejects an incomplete or oversized record | `42n+9` | `n` |
| [framing](framing.lorlib) | `stuffFrame` doubles zeros, appends `0,1` and returns the payload length | `10n+9` | `2n+2` |
| [gather](gather.lorlib) | `gather` appends the words at valid indices in request order and returns the miss count | `8n+5` | `n` |
| [histogram](histogram.lorlib) | `histogram` appends one bin per key and counts keys in range | `13n+4` | `n` |
| [histogram](histogram.lorlib) | `byteHistogram` counts 256 possible byte values with full-width bins | `12n+774` | `256` |
| [merge](merge.lorlib) | `mergeSorted` merges two ascending readers, choosing the left on ties | `14n+1` | `2n` |
| [topk](topk.lorlib) | `selectTop` keeps up to 512 largest unsigned readings, returning zero for a larger request | `240n+2655` | `min(n,512)` |
| [topk](topk.lorlib) | `descending` orders readings from largest to smallest, including ties | `n(11n+16)+5` | `n` |

The [pathname filter](../examples/plugins/paths32.lor) uses
`keepPaths` with a 32,768-byte cap. Its word counter assumes fewer
than 2³² input elements to recognize incomplete names.
See [packed file processing](../docs/PluginFiles.md#pack-input-and-output-bytes).

The [top-k client](../examples/plugins/topk.lor) feeds the selection
to the ordering pass. The [proof](../Proofs/TopK.lean) recovers the
requested prefix of a descending merge sort, including when fewer
readings exist than the requested count.

The [histogram proof](../Proofs/Histogram.lean) identifies each bin with
the number of occurrences of its index. Updates count only within the
new bins. The caller's existing prefix stays intact.

The checker proves the declared resource and owner contracts. The
[library tests](../tests/library.py) check prices and concrete data.
The [merge proof](../Proofs/Merge.lean) identifies the words emitted in
one pass with Lean's `List.merge`. It covers arbitrary input lengths
and proves the result is sorted when both inputs are sorted. The
[compiled merge proof](../Proofs/MergePlugin.lean) extends the output
law to the [open plugin](../examples/plugins/merge.lor), including
the admission and publication conditions. See
[Lorenz libraries in Lean](../docs/Lean.md) for the distinction between
data laws and ordinary replacement checks.
