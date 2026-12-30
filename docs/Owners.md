# Compile an owning procedure

To copy or filter a second owned array into an existing destination,
see [Append one owned array to another](OwnerAppend.md).

The [direct log](../examples/log/direct.lorlib) takes an array, a count
and a sample. It tries to append that many copies of the sample. The
[buffered provider](../examples/log/buffered.lorlib) keeps a temporary
word live during reservation. That one cell can change the result.

Run the examples in one shell with Node.js installed. Start inside the
unpacked download or at the root of a source checkout. The host uses
`LORENZ` to check the compiled bytes before running them.

```sh
if [ -x ./lorenz ]; then
  export LORENZ=./lorenz
else
  lake build lorenz
  export LORENZ=.lake/build/bin/lorenz
fi
dir=$(mktemp -d)
for provider in direct buffered
do
  "$LORENZ" compile "examples/log/$provider.lorlib" "$dir/$provider.wasm" \
    --owner appendSamples --upto 4096 --pages 1 --lengths 1
done
```

`--upto` bounds the initialized input length. By default the array is
**dense**. Its capacity equals its length. A [returned array](#reuse-a-returned-array)
can also bring spare capacity. The binary takes new arguments at each call.
`--lengths 1` asks for the transport price when the incoming array has
one word. The direct provider quotes 132 steps, 13 cells and one frame.
The buffered provider quotes 144 steps, 13 cells and one frame. Each
requires one `Calls` credit to publish.

## Try the same request on both

```sh
node --input-type=module - "$dir" <<'JS'
import {readFileSync} from 'node:fs'
import {dense, loadOwner} from './tools/owner.mjs'

const grant = {steps: 144, cells: 13, frames: 1, calls: 1}
for (const provider of ['direct', 'buffered']) {
  const append = loadOwner(
    readFileSync(process.argv[2] + '/' + provider + '.wasm'),
    'examples/log/' + provider + '.lorlib',
    {name: 'appendSamples', upto: 4096, length: 1})
  const input = dense([1])
  const reply = append(input, [21, 7, 1, 4, 17], grant)
  console.log(provider, reply.offer.tag, reply.owner.read(), reply.owner.capacity)
}
JS
```

The request gives the procedure **21 steps, 7 total cells and 1 frame**.
The last two words ask for four copies of 17. Both calls publish and the
host accepts both results.

| Provider | Procedure cells granted | Result | Capacity | Step peak | Cell peak |
|---|---:|---|---:|---:|---:|
| Direct | 7 | left `[1,17,17,17,17]` | 5 | 18 | 7 |
| Buffered | 7 | right `[1]` | 1 | 15 | 3 |
| Buffered | 8 | left `[1,17,17,17,17]` | 5 | 21 | 8 |

The old allocation stays live during growth. A failed reservation is a
branch in the procedure. The resulting owner depends on what that
branch does. In [`appendPair`](../experiments/review/owners/cases.lorlib)
the first append can succeed and the second can fail. A right result
then includes the first new word. In `preallocate` cancellation can leave
extra capacity even though no words were appended.

### Keep the three measures separate

1. For fresh inputs the **procedure** grant covers staging at `n+3` steps,
   `n+1` cells and zero frames, then the typed call with dispatch. Each
   gate records a peak and a refund. Their difference gives the net cost,
   including cells still live in the returned owner.
2. The **transport** grant pays to execute the plugin that computes the
   decision and receipt. Omit the third argument to use `append.quote.source`.
   The plugin can report a procedure denial even when fully funded.
3. The **guest** bill bounds Wasm execution and deployment. For example,
   the direct build above fits one page and at most 297 guest operations.
   These units exclude the cost of the host callback and JS storage.

`loadOwner` checks the exact bytes against the source and binds the input
length. Use a different checked instance for another length. A synchronous
fourth argument `offer => boolean` can accept or refuse publication.
The default accepts.

Use `installOwner(bytes, source, {name, upto, maxLength})` from the same
module to [install once](PluginHost.md#install-once-for-a-range-of-lengths).
Its result `at` binds a checked procedure as `at(length)` for any source
length from zero through `maxLength`. That maximum defaults to `upto`.
For a two-owner append the destination may still grow to `upto`.

| Status | Meaning | Credits spent | Handle after return |
|---:|---|---:|---|
| 0 | Transport denied | 0 | Original |
| 1 | Procedure grant denied | 0 | Original |
| 2 | No publication credit | 0 | Original |
| 3 | Host refused the offer | 1 | Original |
| 4 | Host accepted the offer | 1 | `reply.owner` |

A throwing callback raises `PublicationError` with a charged `.receipt`.
`reply.offer` contains a tag, capacity, usage and either the appended
suffix or the complete replacement when publication was attempted.
Only acceptance moves the input handle. `read()` gives a copy. Pass
`reply.owner` directly to a [continuation](#reuse-a-returned-array) to
keep its spare capacity. Independent JavaScript copies stay independent.

## Insert into a sorted array

The [insertion procedure](../lib/insert.lorlib) has a different shape.
It tries to reserve one word, appends the largest unsigned value, then
visits the array from left to right carrying the value to insert. The
new last word must participate in the scan.

```sh
src=experiments/review/owners/cases.lorlib
"$LORENZ" compile "$src" "$dir/insert.wasm" --owner insort_right \
  --upto 4096 --pages 1 --lengths 2
node --input-type=module - "$dir" "$src" <<'JS'
import {readFileSync} from 'node:fs'
import {dense, loadOwner} from './tools/owner.mjs'

const insert = loadOwner(readFileSync(process.argv[2] + '/insert.wasm'),
  process.argv[3], {name: 'insort_right', upto: 4096, length: 2})
for (const [xs, steps, cells] of [
  [[1, 6], 44, 7], [[5, 6], 44, 7], [[5, 6], 50, 7], [[1, 6], 11, 6]
]) {
  const input = dense(xs)
  const r = insert(input, [steps, cells, 2, 4])
  console.log(r.status, r.offer?.tag ?? 'denied', (r.owner ?? input).read(), r.spent)
}
JS
```

| Input | Steps | Cells | Outcome | Credits spent |
|---|---:|---:|---|---:|
| `[1,6]` | 44 | 7 | left `[1,4,6]` | 1 |
| `[5,6]` | 44 | 7 | Procedure denied, original retained | 0 |
| `[5,6]` | 50 | 7 | left `[4,5,6]` | 1 |
| `[1,6]` | 11 | 6 | right `[1,6]` | 1 |

All four requests use the same binary and the same transport grant.
Moving the carry past the first item costs six extra steps for `[5,6]`.
The last request fails the reservation before entering the scan. With
one more cell and the same 11 steps the reservation succeeds, then the
procedure runs out of steps. The host never sees a partial publication.

The [measured pass](../Lorenz/Loan/Measured/Source.lean) accounts for the
branch actually taken at every item. Its [stream](../Lorenz/Loan/Measured/Stream.lean)
writes transformed words and tallies steps in one traversal. The
[bound](../Lorenz/Owner/Visit.lean) rules out counter wrap. The sorted
input condition belongs to the algorithm's specification. Execution on
other words still follows the exact source, so inserting 4 into `[6,1]`
produces `[4,1,6]`.

## Reuse a returned array

Insert 3 into `[1,4,8]`, then append two copies of 17 using the space
left by insertion. The two procedures share **68 steps, 10 total cells
and 2 frames**. Each has its own transport grant and one publication
credit. Keep the `insert.wasm` from the previous example.

```sh
log=examples/log/direct.lorlib
"$LORENZ" compile "$log" "$dir/append.wasm" --owner appendSamples \
  --upto 4096 --resume 2 --pages 1 --lengths 4
node --input-type=module - "$dir" "$log" <<'JS'
import {readFileSync} from 'node:fs'
import {composeUsage, dense, loadOwner} from './tools/owner.mjs'

const dir = process.argv[2]
const insert = loadOwner(readFileSync(dir + '/insert.wasm'),
  'experiments/review/owners/cases.lorlib',
  {name: 'insort_right', upto: 4096, length: 3})
const append = loadOwner(readFileSync(dir + '/append.wasm'), process.argv[3],
  {name: 'appendSamples', upto: 4096, resume: 2, length: 4})

const first = insert(dense([1,4,8]), [68,10,2,3])
console.log(first.owner.read(), first.owner.capacity, first.regrant)
const last = append(first.owner, [...first.regrant, 2,17])
console.log(last.owner.read(), last.regrant)
console.log(composeUsage(first.offer.usage, last.offer.usage))
JS
```

| Procedure | Result | Capacity | Step peak | Cell peak | Cells left live |
|---|---|---:|---:|---:|---:|
| Insert | `[1,3,4,8]` | 6 | 57 | 10 | 7 |
| Append | `[1,3,4,8,17,17]` | 6 | 11 | 7 | 7 |
| Together | `[1,3,4,8,17,17]` | 6 | 68 | 10 | 7 |

After insertion `first.regrant` is `[11,10,2]`. The next grant keeps
the total cell limit. The owner already occupies seven cells, including
two spare words. Resuming charges those live cells and zero staging
steps. Even a reduced grant of `[11,7,1]` admits the append. Compacting
first would discard both spare words and require 13 cells for growth.

`--resume 2` allows between zero and two spare words at the bound
length. `loadOwner` obtains the actual count from the handle. With
`--resume 0` a returned owner must be full and still skips staging.
A fresh `dense` handle can enter a fresh build directly. To stage it
alongside a returned handle, use [`prepareOwners`](OwnerAppend.md#keep-the-destination-and-change-the-source)
and pass the resulting handles to a resumed build. To start over from a
returned handle, `compact()` consumes it and makes a dense one.

Only status 4 provides `regrant` and a new handle. To combine the
procedure usage of two consecutive accepted calls, use `composeUsage`.
The larger cell peak and final occupancy determine the combined cell
refund. The [composition proof](../Lorenz/Owner/Carry.lean) covers
continuation on either arm and denial of the second call. It assumes
the first result is taken forward. Keep a separate account of transport
work and credits for every attempt, including refused publications.

## Retry a frame reservation

[`frame`](../examples/owners/frame.lorlib) doubles each zero and terminates
the wire with `0,1`. It tries to allocate the wire while a temporary count
is live. If that fails, it releases the count and tries again. A second
failure returns the original payload.

```sh
src=examples/owners/frame.lorlib
"$LORENZ" compile "$src" "$dir/frame.wasm" --owner frame \
  --upto 4096 --pages 1 --lengths 3
node --input-type=module - "$dir" "$src" <<'JS'
import {readFileSync} from 'node:fs'
import {dense, loadOwner} from './tools/owner.mjs'

const frame = loadOwner(readFileSync(process.argv[2] + '/frame.wasm'),
  process.argv[3], {name: 'frame', upto: 4096, length: 3})
for (const [steps, cells] of [[93,10], [93,11], [130,11], [93,12]]) {
  const input = dense([42,0,7])
  const r = frame(input, [steps,cells,2])
  console.log(cells, r.offer?.tag ?? 'denied', (r.owner ?? input).read(), r.spent)
}
JS
```

| Procedure steps | Cells | Result | Step peak | Credits spent |
|---:|---:|---|---:|---:|
| 93 | 10 | right `[42,0,7]` | 93 | 1 |
| 93 | 11 | Denied, original retained | 130 needed | 0 |
| 130 | 11 | left `[42,0,0,7,0,1]` | 130 | 1 |
| 93 | 12 | left `[42,0,0,7,0,1]` | 93 | 1 |

Eleven cells allow a retry to succeed. That requires paying for the
first plan, a second plan and the final write. Twelve allow the first
attempt to succeed, saving one plan. The ten-cell return refunds five
steps and two cells. The input is still owned at return.

The compiler [measures one pass](../Lorenz/Owner/Speculate.lean) in
private scratch. [Reusing it](../Lorenz/Owner/Retry.lean) requires matching
the reader, arguments, output, scalar result and work. Every attempt
still pays its source price. A right return [discards the tentative
output](../Lorenz/Owner/Rollback.lean) and sends an eight-word receipt
telling the host to retain its input. A denied call publishes neither.

The [path simplifier](../Lorenz/Owner/Prune.lean) remembers comparison
results during a retry. The width and wire limit are unchanged, so it
removes repeated width tests. The balance after releasing the count
can differ, so it retains that test. For this procedure the number of
return paths falls from seven to four.

The source caps the wire at 4,096 words. The transport must still fit
the largest *tentative* output, including a width refusal. With `n`
input words the bound allows `2*n + 2` tentative words and eight receipt
words. A rollback reuses the same scratch for the receipt, as shown by
the [checkpoint proof](../Lorenz/Stream/Measured/Checkpoint.lean).
Including the input, the reservation is `3*n + 10` words. At `n = 4096`
that is 12,298 words.

Remove the two fixed wire limits to allow a frame up to the allocator's
32-bit width. The compiled input still has its own `--upto` limit.
The following commands compare procedure prices and build the larger
encoder in the same page.

```sh
cp lib/framing.lorlib "$dir/"
sed -e 's|../../lib/framing.lorlib|framing.lorlib|' -e 's/ upto 4096//g' \
  "$src" > "$dir/frame-open.lorlib"
"$LORENZ" price "$src" frame 3
"$LORENZ" price "$dir/frame-open.lorlib" frame 3
"$LORENZ" compile "$dir/frame-open.lorlib" "$dir/open.wasm" --owner frame \
  --upto 4096 --pages 1 --lengths 3
```

The public quote at length three falls from 352,429 steps and 24,583
cells to 397 steps and 32 cells. The input-dependent width `2*s + 2`
is eight at that length. A failed first attempt takes no space from
the second. At 4,096 zeroes the new procedure can return 8,194 words,
where the capped procedure would give back the input.

## Replace an imported stream

The [second provider](../examples/owners/framing-fast.lorlib) reads the
length of the immutable payload in place of counting words as it scans.
Keep the client, its export and the host call unchanged. Pass the same
replacement to the compiler and to the host that checks the binary.

```sh
old=lib/framing.lorlib
fast=examples/owners/framing-fast.lorlib
"$LORENZ" compile "$src" "$dir/fast.wasm" --owner frame \
  --upto 4096 --pages 1 --lengths 3 --replace "$old" "$fast"
node --input-type=module - "$dir" "$src" "$old" "$fast" <<'JS'
import {readFileSync} from 'node:fs'
import {dense, loadOwner} from './tools/owner.mjs'

const [dir, src, old, fast] = process.argv.slice(2)
const run = loadOwner(readFileSync(dir + '/fast.wasm'), src, {
  name: 'frame', upto: 4096, length: 3, replace: [[old, fast]]
})
const r = run(dense([42,0,7]), [93,11,2])
console.log(run.quote.source.steps, r.offer.tag, r.owner.read())
JS
```

Expect `219 left [42,0,0,7,0,1]`. The original transport price was
233 steps. The logical retry now needs 88 steps, so the 93-step grant
that used to fail at eleven cells succeeds.

Each `--replace OLD NEW` acts on the graph produced by the previous
swap. Lorenz [rechecks](../Lorenz/Owner/Relink.lean) the provider, the
owning procedure's contract and the wire format. Every funded **transport**
grant stays funded. This matters because an implementation with a
cheaper library price can cost more to compile and run. Check the guest
limits on the resulting build separately.

Ordinary replacement can change the data, logical denials and charges
within the public contract. Add `--same` (and `same: true` for
`loadOwner`) to require a proof of identical transport admission and
offers, including the exact logical receipt. The faster version fails
that test. The comparison is conservative. Even renaming the reader
of a stream that emits several words per visit can exceed its scope.

## Check an optimization across lengths

A loop without an early exit can charge its fixed work and output count
once at entry. If a scan can break, it pays only for the visits entered,
including the one that breaks. The [measurement proof](../Lorenz/Stream/Measured/Instrument.lean)
also handles a fixed repeat nested in a scan.

Moving charges out of the framing loop saved eight operations per input
word but initially added ten to the setup. That would have increased
the price of an empty or one-word request. [Constant propagation and
dead assignment elimination](../Lorenz/Stream/Coalesce.lean) simplify
the initial counter writes. The compiler [compares the two transport
bills](../Lorenz/Owner/Change.lean) before selecting the alternative.
If either work or scratch coverage is inconclusive it keeps the original.
`changes_admitted` proves this preserves every funded transport grant.

| Measured procedure | Transport steps before → after | Guest ceiling before → after | Wasm bytes before → after |
|---|---:|---:|---:|
| Frame, up to 4,096 | `26n + 181` → `18n + 179` | 221,535 → 188,765 | 1,825 → 1,806 |
| Threshold crossings, up to 4,096 | `26n + 122` → `22n + 122` | 192,756 → 176,372 | 1,263 → 1,255 |
| Varint, up to 2,048 | `158n + 116` → `150n + 116` | 405,744 → 389,360 | 1,540 → 1,525 |

The first column of prices applies at each length `n`. The guest ceilings
and sizes describe these particular builds. A new build still needs its
own Wasm certificate. [The tests](../tests/owner_stream.py) include the
two smaller procedures and check both kinds of denial.

## Inspect the wire

```sh
src=examples/log/direct.lorlib
"$LORENZ" certify "$src" "$dir/direct.wasm" --owner appendSamples \
  --upto 4096 --lengths 1 --quote-json
node tools/plugin.mjs "$dir/direct.wasm" 1 144 13 1 1 21 7 1 4 17 \
  --certify "$src" --owner appendSamples --upto 4096
```

A checked `append-v1` call leaves the initialized prefix with the host.
The guest receives its length, the four transport allowances, then the
logical grant and scalar arguments. With `--resume S`, the private
spare word comes immediately after the three procedure grants, before
the scalar arguments. The certified host checks it against
`ownerMaxSpare` in the quote. Raw callers must supply the true spare
within that bound. An `append-v1` offer has eight header words followed
by the initialized suffix.

```text
tag capacity stepPeak stepRefund cellPeak cellRefund framePeak frameRefund
  1        5       18          0        7          1         1           1   17 17 17 17
```

Tags 0, 1 and 2 denote a plain array, left and right. The host combines
the saved prefix with exactly that suffix. The input region remains
reserved in the Wasm layout and the transport price includes its cells.
The [deployment theorem](../Lorenz/Owner/Deployment.lean) permits arbitrary
initial guest memory. It establishes the result and cost bounds without
assuming the input words were copied there.

For `rewrite-v1` the certified host stages the initialized input on every
admitted transport. The guest emits the **complete initialized result**
followed by the same eight receipt words. The host exposes `offer.data`.
A right return also carries the full array. Guest scratch can contain
unpublished data if the logical grant fails. Denial at the transport
gate precedes the input copy and every guest memory access.

Allocating streams use `rewrite-v2`. They stage the same input and can
also return the original with **only** the footer. Codes 4, 5 and 6
mean retain the original as a plain, left or right result respectively.
They require an eight-word packet and enough capacity for the input.
Codes 0, 1 and 2 still mean replacement, even for a new empty array.
In either case `offer.data` holds the complete initialized result.
For the ten-cell example `reply.sent` is `[6,3,93,5,6,2,2,2]`. The
host uses its immutable input and the guest reads each input word once.

The distinction affects deployment. One 64 KiB page holds a maximum of
8,188 input words for `encodeFrom`, an equally long output and the eight
receipt words. `insort_right` needs room for one more output word, so
the corresponding limit is 8,187. `--pages 1` rejects the next length
in both cases.

## Compiler boundary

`--owner` selects an exported procedure. The single-owner forms take
one leading array, zero or more word parameters and one array or
`(array | array)` result. The [two-owner form](OwnerAppend.md) adds a
read-only source array after the destination and returns it unchanged.
The [source witness](../Lorenz/Owner/Witness.lean) follows the actual
typed operations, including supported nested procedure calls. The
[generator](../Lorenz/Owner/Export.lean) first tries an append-only
translation. It also supports a path that ends in one forward mutable
scan with scalar assignments and conditions, optionally preceded by a
scalar prelude and up to 64 appended literal words. Other paths may
return the original array unchanged. Multiple mutable scans and loans
with nested loops or additional readers remain outside this translation.

An allocating stream can target a fresh array and read the unchanged
input prefix. Its body can use assignments, emits, conditions, forward
visits, fixed repeats and loop breaks. Retries must agree on a single
pass. Different stream bodies or arguments can prevent reuse even when
a test input happens to produce identical data. The [owner
experiment](../experiments/review/owners/README.md) includes a separate
hand-written implementation for comparison. Symbolic expansion and
expanded script size have independent limits of 32,768 visits and nodes.

The [sharing pass](../Lorenz/Owner/Share.lean) proposes local bindings,
substitutes their definitions back and checks equality. It [keeps the
change](../Lorenz/Owner/Optimize.lean) only when every original transport
grant still suffices. With `--upto 4096` the tradeoff is measurable.

| Procedure | Transport steps before → after | Guest operations | Bytes | Locals |
|---|---:|---:|---:|---:|
| Direct log | 234 → 132 | 825 → 297 | 2,988 → 1,404 | 15 → 23 |
| Buffered log | 257 → 144 | 979 → 309 | 3,672 → 1,469 | 15 → 24 |
| Preallocate | 159 → 79 | 478 → 170 | 1,343 → 671 | 10 → 14 |
| Append pair | 782 → 182 | 13,735 → 345 | 28,504 → 1,672 | 14 → 26 |

The ordinary [plugin search](Compiler.md) then applies machine caps
and ranks checked builds. `--baseline` selects a Wasm lowering of the
already optimized script.

To compare procedure execution, independent Wasm execution and host
behavior, run these additional tests in a source checkout after
`lake build lorenz`, with Python, Node.js and WABT installed.

```sh
python3 -B tests/owner_compile.py
python3 -B tests/owner_host.py
python3 -B tests/owner_transform.py
python3 -B tests/owner_transform_host.py
python3 -B tests/owner_stream.py
python3 -B tests/owner_stream_host.py
python3 -B tests/owner_swap.py
python3 -B tests/owner_swap_host.py
python3 -B tests/owner_resume.py
python3 -B tests/owner_resume_host.py
python3 -B tests/owner_extend.py
python3 -B tests/owner_extend_host.py
python3 -B tests/owner_handoff.py
```
