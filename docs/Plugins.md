# Run a plugin on new input

A plugin gives a host one operation on one or more immutable arrays
and optional word arguments. Each stage can be a
[stream](Stream.md) or a [mutable scan](#reuse-an-in-place-scan-on-new-data). If every stage accepts and the host supplied a
`Calls` unit, the guest tries to publish the final output once. By
default a nonzero return word means acceptance. The [client can set
its own test](#choose-what-a-return-word-means). All gates, scans, loads,
stores and the call run in WebAssembly.

To compile a procedure that owns and grows its array, see
[Compile an owning procedure](Owners.md). That interface publishes a
suffix or a complete replacement with the exact procedure receipt.

## Try a framed message

Build once. The [client](../examples/plugins/receive.lor) contains
no input data.

```sh
lake build lorenz
l=.lake/build/bin/lorenz
src=examples/plugins/receive.lor
dir=$(mktemp -d)
"$l" check "$src"
"$l" price "$src" 6
"$l" compile "$src" "$dir/read.wasm" --pages 1 --ops 135215
"$l" certify "$src" "$dir/read.wasm" --pages 1 --ops 135215
```

The framing format doubles a zero in the payload. A single `0,1`
terminates the frame. The decoder accepts exactly one complete frame.
Create the input **after** compilation and use the same binary for
each call.

```sh
node tools/plugin.mjs "$dir/read.wasm" 42,0,0,7,0,1 59 12 1 1
node tools/plugin.mjs "$dir/read.wasm" 42,0,0,7,0,1 58 12 1 1
node tools/plugin.mjs "$dir/read.wasm" 0,1,7 35 6 1 1
node tools/plugin.mjs "$dir/read.wasm" 0,1 27 4 1 0
node tools/plugin.mjs "$dir/read.wasm" 0,1 27 4 1 1 --refuse
```

The arguments after the input are steps, cells, frames, call credits,
then any word parameters. The first call delivers `[42,0,7]` and spends
one credit. The next call is short one step. The third has trailing
data. The last two present a valid empty payload.

| Status | Meaning | Attempted payload | Calls spent |
| --- | --- | --- | ---: |
| 0 | Length or budget denied before the first load | none | 0 |
| 1 | Validation failed | none | 0 |
| 2 | Valid data, no call credit | none | 0 |
| 3 | Host refused | present | 1 |
| 4 | Host accepted | present | 1 |

The host can perform a real effect. To pass bytes as words and ask the
host to write a new byte file, run

```sh
printf '\052\000\000\007\000\001' > "$dir/wire"
node tools/plugin.mjs "$dir/read.wasm" --bytes "$dir/wire" 59 12 1 1 --write "$dir/payload"
od -An -t u1 "$dir/payload"
```

Expect `42 0 7`. Repeating the command with the same destination
returns status 3. The sample host refuses an existing path or a word
outside the byte range. A refused call has already used the credit.
The host owns file permissions and handles I/O failures. Lorenz makes
no guarantee of rollback, durability or elapsed time in the host.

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
`[4294967295,0,5,2]`. Pass the same seed twice to the [combined client](../examples/plugins/delta-roundtrip.lor).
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

## Extract a column from a byte file

The [column plugin](../examples/plugins/csv-column.lor) takes a
one-based column number and a flag to skip the header. The example
chooses column 2 and skips row 1. Quoted fields can contain commas,
doubled quotes and line breaks. Each selected field ends with a zero
byte, so a line break inside a field cannot split the output.

```sh
l=.lake/build/bin/lorenz
csv=examples/plugins/csv-column.lor
csvdir=$(mktemp -d)
"$l" compile "$csv" "$csvdir/column.wasm" --pages 1
printf 'id,name\r\n1,"B,D"\r\n2,C' > "$csvdir/table.csv"
n=$(wc -c < "$csvdir/table.csv")
set -- --bytes "$csvdir/table.csv" "$((77*n+63))" "$((2*n+1))" 1 1 2 1
"$l" trace "$csv" "$@"
node tools/plugin.mjs "$csvdir/column.wasm" "$@" --write "$csvdir/names"
od -An -t u1 "$csvdir/names"
```

Both runs produce `[66,44,68,0,67,0]`, the bytes for `B,D` and `C`
with their terminators. This dialect accepts LF and CRLF and permits
an unterminated final line. It rejects empty files, blank records,
ragged rows, a missing column, bad quoting, NUL and non-byte words.
The entire file must pass before any field reaches the host. Byte
values are preserved without text decoding.

At `n` bytes the plugin asks for `77*n+63` steps and `2*n+1` cells.
One extra cell holds a possible final terminator. Input and scratch
fit one Wasm page at the declared limit of 8,191 bytes. The source
`run` and `trace` commands accept `--bytes PATH` for any plugin.
They check the length of the regular file and the supplied grant
before reading data, with one byte mapped to each word. The source
commands simulate the host response. The Node host performs the write.

## Filter records in one scan

The [pathname filter](../examples/plugins/paths.lor) accepts nonempty
NUL-terminated names, as produced by `find -print0`. It writes each byte
to scratch while remembering the last four bytes of the name. At the
terminator, `finish dst (length >= 4) & (tail == suffix);` keeps the name
and terminator on a match. Otherwise the next name can reuse their space.
An empty name or missing terminator invalidates the entire request.

`.csv` packed in big-endian order is `778269558`. The 12 input bytes below
require `25*n + 17 = 317` steps and `2*n = 24` cells. Using the same build
and temporary directory as above, run

```sh
"$l" compile examples/plugins/paths.lor "$dir/paths.wasm" --pages 1
printf 'a.csv\0b.txt\0' > "$dir/names"
node tools/plugin.mjs "$dir/paths.wasm" --bytes "$dir/names" 317 24 1 1 778269558 --write "$dir/selected"
od -An -c "$dir/selected"
```

The host receives `a.csv` and one NUL. The discarded `b.txt` bytes can
remain in scratch. A checkpoint changes the payload length and offers
no secure erasure.

The [sample filter](../examples/plugins/bursts.lor) uses the same operation
on a subset of [GNU Fortran sequential files](https://gcc.gnu.org/onlinedocs/gfortran/File-format-of-unformatted-sequential-files.html).
Each record has a single byte array between two equal four-byte
little-endian lengths. The filter selects records by the maximum raw
sample and subtracts a background level with a floor of zero.
It rejects split records, malformed lengths and truncated input before
calling the host. Both examples accept up to 8,192 bytes in one Wasm
page. [Reproduce the comparison with rescanning](../experiments/review/FINISH.md).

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

Eight copies of 17 are published. A count of nine causes a refusal
with the credit intact. The [unsigned encoder](../examples/plugins/varint.lor)
uses a literal count of four and an early break. It sends the ULEB128
bytes `[229,142,38]`. The [comparison](../experiments/repeat/README.md)
measures module size, source prices and guest instructions separately.

### Visit a prefix or read backwards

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

### Count only possible visits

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

## Keep policy separate from the batch

The [payout example](../examples/plugins/payout.lor) takes two inputs.
One contains payee and amount pairs, the other payee and cap pairs
from the host. A final word gives the expected total. The provider
groups amounts by payee in first-appearance order. The first matching
cap applies. It rejects missing or zero caps, zero amounts, malformed
pairs, overflow, amounts above a cap and an incorrect control total.
The example publishes a list of words. It does not transfer funds.

```sh
p=examples/plugins
client="$p/payout.lor"
"$l" price "$client" 6 4
"$l" compile "$client" "$dir/a.wasm" --pages 1
"$l" relink "$client" "$p/summarize.lorlib" "$p/summarize-once.lorlib"
"$l" compile "$client" "$dir/b.wasm" --pages 1 \
  --replace "$p/summarize.lorlib" "$p/summarize-once.lorlib"
for wasm in "$dir/a.wasm" "$dir/b.wasm"; do
  node tools/plugin.mjs "$wasm" 501,2500,733,1200,501,700 --reader 501,3200,733,1200 1369 16 1 1 4400
  node tools/plugin.mjs "$wasm" 501,2500,733,1200,501,700 --reader 501,3199,733,1200 1369 16 1 1 4400
done
```

Each binary publishes `[501,3200,733,1200]` for the first request.
The second lowers the first cap by one and fails validation without
spending a credit. The [replacement](../examples/plugins/summarize-once.lorlib)
stops summing a payee at the first earlier occurrence. The two
providers have identical gates. Result agreement is tested on the
[comparison inputs](../experiments/review/readers/README.md).

The [second client](../examples/plugins/payout-lengths.lor) uses the
same stream but fixes a price in the two **actual** lengths. For
`b` batch words and `p` policy words, it reserves
`21*b*b + 10*b*p + 37*b + 31` steps and `2*b + p` cells. Only a batch
word starts a policy scan. A long policy alone cannot make that scan
quadratic.

```sh
client="$p/payout-lengths.lor"
"$l" price "$client" 4 128
"$l" compile "$client" "$dir/by-length.wasm" --pages 1
node tools/plugin.mjs "$dir/by-length.wasm" 501,2500,733,1200,501,700 --reader 501,3200,733,1200 1249 16 1 1 4400
```

For four batch words and 128 policy words, the two prices reserve
512,671 and 5,635 steps respectively. The latter also frees 124 cells
of the host's grant. The Wasm memory reservation still has to cover
every input allowed by `upto`.

For this client the [deployment proof](../Proofs/Payout.lean) covers
both [submitted binaries](../Proofs/PayoutBytes.lean), every pair of
input arrays with i32 lengths, all control words and grants, and both
host replies. It requires initialized prefixes only on admission.
The [specification](../Proofs/PayoutNatural.lean) sums natural numbers,
so wrapping a word cannot turn an excessive amount into a valid one.
Every attempted report contains each distinct payee once, in order
of first appearance, and preserves the control total.

| Provider | Bytes | Guest operation ceiling | Operand slots | Control depth |
| --- | ---: | ---: | ---: | ---: |
| Original | 583 | 14,715,993 | 4 | 7 |
| Replacement | 591 | 14,715,989 | 4 | 8 |

Both use 23 locals and one page. The swap preserves status, attempted
payload and credits spent. For batch `[3,1]`, policy `[3,0,3,1]` and
control `1` the first cap is zero. Both reject, yet the original can
write two words to scratch while the replacement writes none.
Run `lake build Proofs.Payout` and `lake env lean --run tests/Plugin.lean`
to check the proofs, compare fresh bytes and test that difference.

For `run` and `trace`, supply arrays in signature order with `--reader CSV`
for each additional input. Use `-` for an empty array. With a scalar
limit each CSV may contain up to the larger of 4,096 words and that
limit. With a tuple, the CLI checks all words in the CSV before it
reports an over-capacity denial.
Use files when a list would exceed your shell's argument limit.

With files, choose `--bytes PATH` or `--u32le PATH` for the first input.
Each subsequent file can independently use `--reader-bytes PATH` or
`--reader-u32le PATH`. Keep CSV and file readers in separate requests.
A byte file supplies one unsigned word per byte. A u32le file supplies
one word per four bytes, least significant byte first. A partial word
is a file error. Admission and certification use word counts. The
host checks every file length and the grant before reading payloads.
Keep the files stable throughout a request. A size check cannot detect
every concurrent edit.

## Pass a decoded batch directly to a validator

[Framed payout](../examples/plugins/framed-payout.lor) uses the existing
decoder and payout providers unchanged. It passes the decoder's retained
output to the **first reader** of the next stream. A malformed frame
skips payout. A bad policy check skips publication. In either case the
entire call allowance remains available.

```lorenz
use "decode-frame.lorlib";
use "summarize.lorlib";
plugin decodeFrame upto 512 budget steps 8*n + 7 width n
  then payout(batch, policy)
    budget steps 21*len(batch)*len(batch) + 10*len(batch)*len(policy) + 37*len(batch) + 27
    width len(batch)
  publish with quota(Calls);
```

Supply the first stage's readers followed by the remaining readers of
each later stage. Supply every word argument in stage order. The only
external arrays here are `wire` and `policy`. The only word is `control`.

```sh
p=examples/plugins
client="$p/framed-payout.lor"
"$l" price "$client" 8 4
"$l" compile "$client" "$dir/both.wasm" --pages 1 --lengths 8,4 --request-ops 3842
"$l" trace "$client" --wasm "$dir/both.wasm" 7,10,8,5,7,3,0,1 --reader 7,20,8,5 2064 28 1 1 18
node tools/plugin.mjs "$dir/both.wasm" 7,10,8,5,7,3,0,1 --reader 7,20,8,5 2064 28 1 1 18
"$l" compile "$client" "$dir/swapped.wasm" --pages 1 \
  --replace "$p/decode-frame.lorlib" "$p/decode-frame-fast.lorlib" \
  --replace "$p/summarize.lorlib" "$p/summarize-once.lorlib"
```

The call attempts `[7,13,8,5]`. The original build executes 1,343 guest
instructions. Lower the steps to 2,063 and the gate denies before any
input load. Lower the first cap to 12 instead and the second pass
rejects without spending a credit. Apply `--replace` in order. Each
substitution must pass the library and client checks on the graph left
by the preceding one. Use the same substitutions during certification.

For wire length `n` and policy length `p`, the decoder promises at most
`n` output words. The gate prices payout at that length and reserves
`21*n*n + 10*n*p + 45*n + 40` steps and `3*n + p` cells. The first pass
pays for dispatch and validation, the second for those and up to one
quota split and call. The next pass reads the actual output length.
If many words were escaped the reservation can exceed what the shorter
batch needs. [The comparison](../experiments/review/pipeline/README.md)
measures that gap against host chaining and a hand-fused implementation.
A [second experiment](../experiments/review/pipeline/RESERVATIONS.md)
finds that a late affordability check can spend steps before refusing
a request that the current gate denies for free.

[Source usage](../Lorenz/Plugin/Pipeline/Usage.lean) counts one reusable
frame. The guest uses two live function activations, the entry wrapper
and one helper. The target counts the wrapper's locals plus the larger
helper's locals. [The deployment proof](../Lorenz/Plugin/Pipeline/Deployed.lean)
checks the outcome, access restrictions and instruction charge for
both functions in one memory. Only the last helper may call the host.
The intermediate **is visible in exported memory** even after rejection.

For the four [checked binaries](../Proofs/FramedBytes.lean),
[the application proof](../Proofs/FramedPayout.lean) establishes when
a payload reaches the host. The entire wire must frame one valid batch,
the request must be funded and at least one credit must be available.
The attempted report preserves the natural total and respects the first
cap for each payee, even if the host refuses it. Replacing either or
both providers preserves status and attempted words for every request.
The proof allows different bills and different old scratch contents.
An arbitrary replacement that passes `relink` needs its own proof about
the data.

## Add an output frame without another call

Repeat `then` to connect another provider. The
[return payout client](../examples/plugins/return-payout.lor) adds
`then stuffFrame budget steps 10*n + 9 width 2*n + 2 accept 1` before
`publish`. The encoder returns the number of input words. Accepting
zero lets a valid empty report send the frame `[0,1]`.

```sh
report=examples/plugins/return-payout.lor
"$l" compile "$report" "$dir/report.wasm" --pages 1 --lengths 8,4
"$l" trace "$report" --wasm "$dir/report.wasm" 7,10,8,5,7,3,0,1 --reader 7,20,8,5 2157 38 1 1 18
node tools/plugin.mjs "$dir/report.wasm" 7,10,8,5,7,3,0,1 --reader 7,20,8,5 2157 38 1 1 18
"$l" trace "$report" 7,10,8,5,7,3,0,1 --reader 7,20,8,5 2156 38 1 1 18
```

The funded request offers `[7,13,8,5,0,1]` once. The default build
executes 1,512 guest instructions. A shortfall of one step denies
the whole request before the decoder reads anything. If any private
stage rejects its input, the wrapper stops and retains the credit.
The [reply proof](../Proofs/ReturnPayout.lean) follows the original
providers through the submitted bytes. It also proves the same
source result for all four decoder and payout combinations.

For `k` stages, add the stage prices, including any client tests, and
`2*k + 2` steps for dispatches, flag tests, one split and one host call.
Price each next reader zero at the preceding width ceiling.
Add the external input lengths once. For scratch, reserve the largest
sum of two consecutive width ceilings. A single pass needs only its
own width. For the payout, the three ceilings are 8, 8 and 18 words.
The gate asks for `8 + 4 + max(8 + 8, 8 + 18) = 38` cells. Each pass
[returns the old buffer](../Lorenz/Plugin/Pipeline/Usage.lean) after
its last read. One source frame suffices for all stages.
The parser accepts up to 64 stages. The usual expression size,
address and target limits still apply.

The compiler [alternates two scratch regions](../Lorenz/Plugin/Pipeline/Handoff.lean).
By the time the encoder runs, the decoder's output is dead. The encoder
can therefore use that space, even when it needs more room than the
decoder did. The wrapper reserves the larger of the two widths.
Use the `scratch` export to locate the final payload. Intermediate
data may be visible or overwritten, including on failure.

The [framed histogram](../examples/plugins/framed-histogram.lor)
uses this layout to count keys and frame the bins. For a 4,002-word
wire the gate asks for 16,010 cells. The entire deployment through
4,095 words fits in one 16,384-word page. It holds 4,095 input words,
8,192 words for either decoded keys or encoded counts, and 4,095 bins.

```sh
bins=examples/plugins/framed-histogram.lor
"$l" target "$bins" --lengths 4002 --pages 1 --ops 540000
"$l" trace "$bins" 2,0,0,2,9,0,1 249 30 1 1
```

This wire decodes to `[2,0,2,9]`. The key 9 has no bin. The histogram
is `[1,0,2,0]` and the only offer is `[1,0,0,2,0,0,0,1]`.
The [counting proof](../Proofs/FramedHistogram.lean) covers every
published bin, including a refusal by the host. For malformed frames
it also identifies the guest charge up to the decoder's early exit.

## Read a table by index

The [gather plugin](../examples/plugins/gather.lor) reads requested
positions from a second input. Its [`budget infer`](Stream.md#infer-prices-in-reader-lengths)
declaration charges six steps per index and eleven fixed steps including
publication, with one scratch word per index. It publishes only when all lookups
succeed. A missing entry makes the request invalid and leaves the call
credit unspent.

```sh
srcTable=examples/plugins/gather.lor
"$l" compile "$srcTable" "$dir/gather.wasm" --pages 1
node tools/plugin.mjs "$dir/gather.wasm" 35,17,42,3 --reader 2,0,2 29 10 1 1
node tools/plugin.mjs "$dir/gather.wasm" 35,17,42,3 --reader 2,4,2 29 10 1 1
```

The first publishes `[42,35,42]`. The second requests position 4 in
a four-word table. The guest evaluates an index once and checks it
against that reader's length as an unsigned word before computing
the byte offset. Only a hit can load a word and bind the name.

[The proof for these bytes](../Proofs/Gather.lean) covers every input
and host reply. A miss suppresses publication, even though later hits
can still write to scratch. In the second example scratch contains
`[42,42]`. Hosts must use the payload passed to `publish`. An empty
request list is valid and can publish `[]`.

[Measurements](../experiments/review/lookup/README.md) compare this
with a scan that breaks at the requested position.

## Call a read-only array function

The [interval counter](../examples/plugins/ranges.lorlib) uses the
[search library](../lib/search.lorlib) for every pair of endpoints.
The first reader holds unsigned timestamps in ascending order.
The next two hold lower and upper bounds in query order.

```lorenz
let count = 0;
for a in lows, b in highs {
  call closed_interval_count(times, a, b) into count;
  emit dst count;
}
```

```sh
ranges=examples/plugins/ranges.lor
"$l" compile "$ranges" "$dir/ranges.wasm" --pages 1
"$l" price "$ranges" 4096 4096 4096
"$l" price "$ranges" 4096 1 1
"$l" growth "$ranges" countInRanges --fixed times 4096 --at 1
node tools/plugin.mjs "$dir/ranges.wasm" 0,1,2,2,2,9 --reader 2,0,5 --reader 3,0,4 256 15 1 1
```

This sends `[3,1,0]` in one call. The first interval includes all
three copies of 2. The second counts the timestamp 0. The third has
reversed endpoints. The client checks ordering once. A decrease or
unequal endpoint counts invalidates the whole batch, even if the scan
has written private results. No invalid batch can spend a credit.

Declare a writable word before `call`. The first argument must be an
immutable stream reader. The remaining arguments are word expressions
evaluated in the caller's scope before writing the result. Each call
pays for argument evaluation, one dispatch step and the callee's
published step price at the reader's length. Here the two argument
reads and the [search](../Proofs/SearchPrice.lean) together with
dispatch cost exactly `8*bits(len(times)) + 32` steps. A valid batch
with credit attempts one publication, even when it has no queries.

Write `t` for the timestamp count and `q` for the shorter endpoint
count. The plugin reserves `10*t + q*(8*bits(t) + 36) + 16` steps
and the input size plus `q` cells. Checking order contributes `10*t`
once. At 4,096 timestamps, each extra pair adds 140 steps and three
cells. One pair needs 41,116 steps and 4,099 cells. A full page of
4,096 pairs needs 614,416 steps and 16,384 cells. The `growth` command
prices the stream alone, so add four steps for the plugin.

The [proof for the exact module](../Proofs/RangesBytes.lean) checks
the same publication rule for every input and grant. It also proves
that restricting access to the initialized prefixes and private
result leaves both the answer and the guest instruction count unchanged.
The [comparison](../experiments/review/queries/README.md) measures a
scan, a hand-written binary search and the library on the same data.

The [Wasm compiler](../Lorenz/Plugin/Query.lean) currently accepts
single-array, read-only functions with assignments, `partition`,
full-array calls of the same form and a final word return. It inlines
them with private locals. The [search proof](../Lorenz/Plugin/Seek.lean)
covers arbitrary input order. Sortedness is needed for the answer
to count timestamps, so the client checks it before publication.

The compiler bounds the search loops by the bit length of the table's
capacity. At 4,096 timestamps this takes at most 13 rounds. The selected
build reserves 4,575,360 guest instructions for 4,096 pairs. The
`--baseline` build allows 32 rounds and reserves 10,645,632. Both
implement the same admission gate and fit in 1,084 bytes. The source
price uses the actual table length in either build.

### Give each reader its own capacity

A [compact client](../examples/plugins/ranges-compact.lor) can use
the same counter for a large table with small query batches.

```lorenz
use "ranges.lorlib";

plugin countInRanges upto (16000, 128, 128) publish with quota(Calls);
```

Supply one unsigned word count per immutable reader, in signature
order. Zero is allowed. Scalar arguments and the destination take no
position in the tuple. For a single limit `upto 4096`, each reader
can hold up to 4,096 words. With `then`, list all external readers
in stage order. Skip reader zero of each later stage. Its reservation
comes from the preceding stage's width. For example, if the first
stage takes a batch and the second takes its result and a policy,
`upto (4096, 12)` reserves 4,096 batch words and 12 policy words.

```sh
compact=examples/plugins/ranges-compact.lor
"$l" compile "$compact" "$dir/compact.wasm" --pages 1 --ops 1000000
"$l" certify "$compact" "$dir/compact.wasm" --lengths 16000,128,128 --quote-json
node tools/plugin.mjs "$dir/compact.wasm" 0,1,2,2,2,9 --reader 2,0,5 --reader 3,0,4 256 15 1 1
```

The table, both query arrays and the result fill exactly 16,384 words.
At full capacity the source grant is 178,960 steps and 16,384 cells.
The module has a ceiling of 470,540 guest instructions. Changing only
the declaration to `upto 16000` reserves four pages and 19,120,128
instructions. Both modules price the same valid request identically
in source units. The tighter deployment refuses 129 lower endpoints,
even with space left over in the table. An over-capacity invocation
returns status 0 before staging or guest data access and keeps every
credit. A `price` or `--lengths` query reports the offending reader.

The [proof](../Proofs/RangesBytes.lean) covers both the 4,096-word
and compact layouts. The [tests](../tests/plugin_caps.py) exercise
each region at capacity and reuse the instance with shorter data.

### Publish an interval report on one page

The [telemetry client](../examples/plugins/telemetry.lor) uses the
same counter, then writes each count as two big-endian bytes. It
accepts up to 15,744 sorted timestamps and 128 inclusive intervals.
A reversed interval counts zero. Decreasing timestamps or unequal
endpoint counts invalidate the whole report.

```lorenz
use "ranges.lorlib";

stream send16(mut array dst, array counts) steps infer {
  for count in counts {
    emit dst (count >> 8);
    emit dst (count & 255);
  }
}

plugin countInRanges upto (15744, 128, 128) then send16 accept 1 publish with quota(Calls);
```

```sh
telemetry=examples/plugins/telemetry.lor
"$l" compile "$telemetry" "$dir/telemetry.wasm" --pages 1 --ops 500000 --allow Calls=1
"$l" certify "$telemetry" "$dir/telemetry.wasm" --lengths 15744,128,128 --quote-json
LORENZ="$l" node tools/plugin.mjs "$dir/telemetry.wasm" 0,1,2,2,2,9 \
  --reader 2,0,5 --reader 3,0,4 288 21 1 1 --write "$dir/packet16" \
  --certify "$telemetry" --pages 1 --ops 500000 --allow Calls=1
od -An -tu1 "$dir/packet16"
```

The call offers `[0,3,0,1,0,0]` for counts 3, 1 and 0. One credit
pays for the attempt, including a refusal. The host writes a byte
per word. In guest memory each byte still occupies a 32-bit word.
At full capacity the 16,000 input words, 128 private counts and
256 output words occupy one page. The quote is 177,557 steps,
16,384 cells and one source frame.

| External capacities | Wasm pages | Certified guest instructions | Module bytes |
| --- | ---: | ---: | ---: |
| `15744` | 6 | 19,381,047 | 1,320 |
| `(15744, 128, 128)` | 1 | 470,083 | 1,342 |

The larger deployment must also handle 15,744 intervals. Both use
the same stages and source pricing. The [application proof](../Proofs/Telemetry.lean)
uses the timestamp limit to show no count can overflow 16 bits.
The [binary proof](../Proofs/TelemetryBytes.lean) connects that result
to the selected module. The [tests](../tests/plugin_telemetry.py)
cover a full page, shorter requests on the same instance, exhausted
credits and a host that refuses to overwrite an existing file.

## Update pending output

The [histogram](../examples/plugins/histogram.lor) emits one zero
per key, then increments the bin at each in-range key with
`update bins[x] as count = count + 1 into hit;`. This client ignores
misses. The [byte histogram](../experiments/histogram/bytes.lor)
starts with 256 bins and rejects a miss. Both use the same
[update rule](Stream.md#pending-output).

```sh
hist=examples/plugins/histogram.lor
"$l" compile "$hist" "$dir/hist.wasm" --pages 1 --ops 500000
"$l" certify "$hist" "$dir/hist.wasm" --lengths 4096 --request-ops 250000
node tools/plugin.mjs "$dir/hist.wasm" 2,0,2,9 62 8 1 1
node tools/plugin.mjs "$dir/hist.wasm" 2,0,2,9 62 7 1 1
```

The first request sends `[1,0,2,0]`. The second falls one cell short
and is denied before any access. At 4,096 keys the
[comparison](../experiments/histogram/README.md) gives the scan per bin
a ceiling of 335,695,921 instructions. Indexed updates need 245,813,
using the same 8,192 cells. The deployed limit is 8,192 keys.

The [source proof](../Proofs/Histogram.lean) shows that a pass
costs exactly `13*n + 6` steps, even when some keys miss. The
[deployment proof](../Proofs/HistogramBytes.lean) checks the 323-byte
module and shows that every published bin equals the number of
occurrences of its key. An admitted batch is too short to wrap a counter.

### Save counts larger than 255

A bin count can exceed one byte. `--write-u32le` saves every unsigned
word without narrowing. Here 300 zero keys produce a first bin of 300,
whose four bytes in hexadecimal are `2c 01 00 00`.

```sh
python3 -c 'import sys; sys.stdout.buffer.write(bytes(4*300))' > "$dir/keys"
"$l" trace "$hist" --wasm "$dir/hist.wasm" --u32le "$dir/keys" 3910 600 1 1
LORENZ="$l" node tools/plugin.mjs "$dir/hist.wasm" --u32le "$dir/keys" 3910 600 1 1 \
  --write-u32le "$dir/counts" --certify "$hist" --pages 1
od -An -tx1 -N4 "$dir/counts"
```

The Node host creates a new file. An existing destination refuses
the publication and consumes the call credit. `--write` continues
to accept only byte values. Both output modes keep the full payload
in the JSON receipt. A failed write can leave a partial file.

## Select the largest readings

[Top-k](../examples/plugins/topk.lor) accepts up to 4,096 unsigned
readings and a requested count `k`. It publishes the largest `k`
readings in descending order, with duplicates. A short input gives
only the available readings. A funded request for zero offers `[]`.
A request above 512 is invalid and cannot spend a call credit.

```sh
pick=examples/plugins/topk.lor
"$l" compile "$pick" "$dir/top.wasm" --pages 1 --ops 10000000
"$l" price "$pick" 4
node tools/plugin.mjs "$dir/top.wasm" 0,4294967295,2,2 3868 12 1 1 3
```

Expect `[4294967295,2,2]`. The first stage uses 32 scans to find
the greatest cutoff reached by enough samples. It emits copies of the
cutoff, then replaces a prefix with the readings strictly above it.
The second stage orders only these candidates. At 4,096 readings this
takes at most 3,877,484 source steps, 5,120 cells and one frame. The
804-byte binary fits one page and at most 9,383,603 guest instructions.

The [specification](../Proofs/TopKSpec.lean) takes a prefix of a
descending merge sort. The [execution proof](../Proofs/TopKBytes.lean)
checks the exact result and restricts scratch access to the actual
number selected. For `n` readings set `m = min(n,512)`. The source gate
reserves `240*n + m*(11*m + 16) + 2668` steps and `n + 2*m` cells.
The example above uses 1,638 steps and ten cells. The host can quote
before seeing `k`, so it allows for four results even when asked for three.

The [comparison](../experiments/topk/README.md#pricing-only-real-samples)
also tests a client that keeps the earlier gate by inserting
`budget steps 240*n + 2655 width 512` just after `upto 4096`.
That client denies the grant shown above. Both versions publish the
same three words when given the previous grant of 2,895,404 steps
and 1,028 cells.

### Price the count supplied by the caller

The [counted client](../examples/plugins/topk-count.lor) uses the
[same library](../lib/topk.lorlib) with one extra clause.

```text
plugin selectTop upto 4096 width <= arg(0) then descending accept 1 publish with quota(Calls);
```

The clause asks the compiler to prove that the first pass's scratch
peak fits the requested count, even if that pass ultimately rejects.
It cannot rely on words that have yet to be read from the array.
The gate can now set `m = min(n,512,k)` before the first load. The
selection step allowance stays fixed for a given input length. Both
scratch buffers and the quadratic ordering pass are priced at `m`.

```sh
counted=examples/plugins/topk-count.lor
"$l" compile "$counted" "$dir/top-count.wasm" --pages 1
"$l" price "$counted" 4096 --words 8
"$l" certify "$counted" "$dir/top-count.wasm" --lengths 4096 --words 8 --request-ops 2809939
"$l" trace "$counted" --wasm "$dir/top-count.wasm" 0,4294967295,2,2 3775 10 1 1 3
LORENZ="$l" node tools/plugin.mjs "$dir/top-count.wasm" 0,4294967295,2,2 3775 10 1 1 3 \
  --certify "$counted" --words 3
```

The last two calls return `[4294967295,2,2]`. With 4,096 inputs and
eight requested results, the grant falls to 986,540 steps and 4,112
cells. The 828-byte module still fits one page. With 512 results the
source grant is unchanged and the larger gate adds eight guest instructions
to the deployment ceiling. The [proof for these bytes](../Proofs/CountTopK.lean)
shows that the two clients agree exactly when they make the same
admission decision.

Write `width <= arg(i)` immediately before `then` or `publish`. Count
only this stage’s word arguments, starting at zero. This position stays
fixed if a replacement renames a parameter. The replacement must
prove the same claim. The checker currently recognizes bounded
countdowns such as `repeat min(k,512)` with at most one emission
per iteration. It refuses an unproved claim.

The [window client](../examples/plugins/window.lor) takes an offset
and a count. It uses `arg(1)`, checks the interval and emits distinct
values in order of first appearance. This request offers `[7,9,3]`.

```sh
win=examples/plugins/window.lor
"$l" price "$win" 6 --words 1,4
"$l" trace "$win" 5,7,9,7,3,2 330 14 1 1 1 4
```

At the command line, pass every word in stage order to `--words`.
Omitting it gives an upper bound for all words. A grant smaller than
that bound may still succeed.

### Limit the size of a reply

The [alarm report](../examples/plugins/alarms.lor) takes readings, a
threshold and a packet allowance. It publishes a zero followed by the
zero-based positions of readings at or above the threshold. If those
positions would overflow the allowance it sends a one and the count
instead. Fewer than two slots invalidate the request. A host refusal
spends a credit and ends the attempt.

```sh
alarm=examples/plugins/alarms.lor
"$l" compile "$alarm" "$dir/alarm.wasm" --pages 1
"$l" certify "$alarm" "$dir/alarm.wasm" --lengths 16128 --words 10,64 --quote-json
node tools/plugin.mjs "$dir/alarm.wasm" 10,3,14,2,10 4019 9 1 1 10 4
node tools/plugin.mjs "$dir/alarm.wasm" 10,3,14,2,10 4019 7 1 1 10 2
```

The same module sends `[0,0,2,4]` with four slots and `[1,3]` with two.
With `n` readings and `r` slots, the gate reserves `29*n + 3874` steps,
`n + min(r,256)` cells and one source frame. At 16,128 readings and
64 slots it asks for 16,192 cells. With one fewer cell, even the short
report is denied before any sample is read. To ask for the summary in
less space, set a smaller allowance before invoking the guest.

The one-page layout reserves the full 256-word buffer. A final
`width <= arg(1)` narrows the source charge. Even with one stage,
an argument-dependent width uses a wrapper and a private helper,
so allow two guest frames. [The proof](../Proofs/Alarms.lean) covers
the exact output and the peak scratch used by the checked bytes.

### Pass sensor readings through six stages

The [sensor client](../examples/plugins/cascade.lor) scans from newest
to oldest, removes missing values, clips readings to 65,535 and averages
adjacent samples. It keeps rises at or above a chosen threshold, then
uses the same two top-k stages to offer the largest rises. The value
`4294967295` marks a missing reading.

```sh
sensor=examples/plugins/cascade.lor
"$l" compile "$sensor" "$dir/sensor.wasm" --pages 1 --bytes 2048
"$l" certify "$sensor" "$dir/sensor.wasm" --lengths 10 --words 10,10,10,2,10,4 --quote-json
node tools/plugin.mjs "$dir/sensor.wasm" 2,30,3,7,20,6,4294967295,9,31,7 6070 30 1 1 10 10 10 2 10 4
```

The six words are the first three scan limits, the minimum rise,
the number of averages to inspect and the requested number of results.
At length ten the four bounded scans reserve 125, 155, 207 and 267
steps. The entire request needs a grant of 6,070 steps. With 6,069
the gate declines before the first load. Only two rises qualify and
the host sees one offer of `[13,8]`. With 29 cells the same request denies before reading the samples. The
reservation must also cover inputs without missing readings.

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

## Choose what a return word means

[Gather](../lib/gather.lorlib) returns a count of misses. A complete
selection has count **zero**. [The encoder](../lib/framing.lorlib)
returns the length of the payload. Zero is a valid length. Both streams
can be used unchanged in a [single client](../examples/plugins/gather-frame.lor).

```lorenz
plugin gather upto 4096 accept result == 0
  then stuffFrame accept 1
  publish with quota(Calls);
```

The first test permits the second pass only if every index was valid.
The second test always accepts, even when the encoder framed an empty
list. Omitting both tests would reject every complete selection and
authorize publication of partial results when some indexes miss.

```sh
pick=examples/plugins/gather-frame.lor
"$l" compile "$pick" "$dir/pick.wasm" --pages 2
node tools/plugin.mjs "$dir/pick.wasm" 10,0,7 --reader 1,2 80 16 1 1
node tools/plugin.mjs "$dir/pick.wasm" 10,0,7 --reader 1,3 80 16 1 1
node tools/plugin.mjs "$dir/pick.wasm" 10,0,7 --reader - 80 16 1 1
```

The first call sends `[0,0,7,0,1]`. The second skips the encoder and
spends no credit. The third sends `[0,1]`. [The proof](../Proofs/GatherFrame.lean)
shows that decoding any attempted publication recovers the requested
table positions in order, including repeats. The limit also keeps the
miss count from wrapping to zero.

Use `accept` after a stage's optional `budget`. Write an ordinary word
expression with literals and the returned `result`. The predicate has
no access to provider locals, parameters or helpers. For a stream without
a return word, give a test without `result`, such as `accept 1`.
A nonzero test value accepts. The [charge](../Lorenz/Stream/Accept.lean)
is the expression cost plus one assignment, on top of the provider price.
Here the two tests add four and two steps respectively. Neither changes
the output or scratch width.

## Check the guest budget for one request

The source price controls admission. A host can also require a limit on
the **Wasm instructions** the guest can execute. Use the same certified
module for every request, and pass lengths in reader order.

```sh
client="$p/payout-lengths.lor"
"$l" certify "$client" "$dir/by-length.wasm" --lengths 4,128 --request-ops 13000
"$l" target "$client" --lengths 128,4
"$l" target "$client" --lengths 4,128 \
  --replace "$p/summarize.lorlib" "$p/summarize-once.lorlib"
```

The first check succeeds with `guest_ops<=12177`. Swapping the lengths
raises the ceiling to 577,369. The replacement needs a ceiling of 12,173
at the original lengths. At a limit of 12,175 the host can certify only
the replacement despite identical source gates. The [comparison](../experiments/review/OPTIMIZE.md)
also shows why the reference builds give a different answer. A failed
check means the bound is too high to certify. Many paths cost less.

`--ops` still limits the whole deployment (14,715,993 for this client).
`--request-ops` checks a bound for the given lengths. The compiler can
use it to select a fitting implementation. `certify` always checks the
exact submitted bytes. There is no extra runtime gate. Match the actual
lengths and binary to the ones certified. Both counts exclude the cost
of the host callback.

Use `--min request-ops` with `--lengths` to minimize the certified
quote for a particular request. Include `--words` when the bound depends
on a word argument. All deployment limits still apply. Ties use the
ordinary deployment order. The [minimum proof](../Lorenz/Plugin/Search.lean)
compares the checked candidates that fit the deployment limits.

```sh
l=.lake/build/bin/lorenz
packet=experiments/review/request/packet.lor
"$l" target "$packet" --bytes 840 --lengths 2048 --words 8
"$l" target "$packet" --bytes 840 --lengths 2048 --words 8 --min request-ops
```

This client validates all 2,048 timestamps, then encodes up to eight.
At 840 bytes only one stage can have its repeat expanded. The default
optimizes the largest deployment request. It quotes 214,131 guest
operations here. Expanding the validator loop instead quotes 195,915,
but raises the deployment bound from 471,171 to 508,035. Both choices
need the same source grant. The [test](../tests/plugin_objective.py)
checks where the preferred build changes and replays both in Wasm.

For multiple stages the deployment ceiling follows each reader separately.
If stage one can emit at most two words and stage two also reads a
four-word policy, the two scans cost at most two and four visits.
If stage one can expand to 14 words, the policy scan still needs only
four visits. The [bound](../Lorenz/Plugin/Pipeline/Ceiling.lean) uses
the producer's promised width even when the memory layout reserves a
larger stride. The [test](../tests/plugin_chain.py) checks both directions.

With `--lengths` the checker can also prove that a particular producer
writes less than it promises. The [gather client](../examples/plugins/gather-frame.lor)
allows a write for every word of the longer reader. Its implementation
only emits while visiting indexes. With one index the formatter therefore
receives at most one word, even for a full table.

```sh
select=examples/plugins/gather-frame.lor
"$l" compile "$select" "$dir/select.wasm"
"$l" certify "$select" "$dir/select.wasm" --lengths 4096,1 --request-ops 211
"$l" certify "$select" "$dir/select.wasm" --lengths 1,4096 --request-ops 290956
```

Both requests have the same source gate. The first can require all 211
instructions. The second can require all 290,956. The [handoff proof](../Lorenz/Plugin/Pipeline/Bound.lean)
bounds the retained output by both the published width and the writes
possible in the linked body, including any later discarded writes.

The sample host can bind the certificate to a private copy of the module
and the actual lengths before instantiation. Pass `--certify` and the
trusted source after the usual arguments. Put all compiler caps and
any `--replace OLD NEW` after that. For this six-word by four-word
request the ceiling is 2,261.

```sh
LORENZ="$l" node tools/plugin.mjs "$dir/by-length.wasm" 501,2500,733,1200,501,700 \
  --reader 501,3200,733,1200 1249 16 1 1 4400 \
  --certify "$client" --pages 1 --request-ops 2261
```

Lower the last number to 2,260 and the host refuses to load the module.
A certification error occurs before any guest status or call. The host
uses the `lorenz` executable on `PATH` unless `LORENZ` points to another
copy. The command `lorenz certify SOURCE -` reads the submitted bytes
from standard input, so the engine consumes the same bytes checked by
the compiler even if the file is replaced.

For repeated calls from JavaScript, use a trusted source path and bind
the lengths once. The returned function checks the lengths on each call,
before accessing the elements. Other data of the same lengths are fine.

```js
import {loadCertified} from './tools/plugin.mjs'

const run = loadCertified(bytes, 'examples/plugins/payout-lengths.lor',
  [6, 4], ['--pages', '1', '--request-ops', '2261'])
const {source, guest} = run.quote
const reply = run([[501,2500,733,1200,501,700], [501,3200,733,1200]],
  [source.steps, source.cells, source.frames, source.calls, 4400], publish)
```

`run.quote` is frozen. The host obtains it in the same certification
that checks the bytes. The unchecked `load` helper has no quote.
Other hosts can read the same record from standard output.

```sh
"$l" certify "$client" "$dir/by-length.wasm" --lengths 6,4 --quote-json
```

The `lorenz.plugin.v1` record includes the ordered `lengths`, the number
of scalar parameters (`wordCount`) and two sets of bounds. For these
lengths `source` reserves 1,249 steps, 16 cells, one frame and at most
one call. `guest.ops` is the instruction ceiling
for **this request shape**. The remaining guest fields give the program's
`bytes`, fixed `pages`, `locals`, `stack`, `control` and live guest `frames`.

For a client with `width <= arg(i)`, supply `--words` with `--quote-json`.
This produces a `lorenz.plugin.v2` record that also binds the ordered
`words`. Only these values and lengths license a prediction about the
first failed gate. Other clients can opt into the same format. Without
`--words` they keep `v1`.

```sh
"$l" certify "$counted" "$dir/top-count.wasm" --lengths 4 --words 3 --quote-json
```

In Node, use `loadCertified(bytes, source, [4], ['--words', '3'])`.
The runner checks the words as well as the lengths before staging
data, even for grants that cannot pay for execution.

When serving a queue, reserve steps and instructions **before** running
the guest. The same cells, frame slots and memory page can serve the next
request. Debit calls by `reply.spent`, including refusals. A throwing
callback has already spent a credit. Keep the work reservation and use
the `PublicationError` receipt for its call debit. A reply alone cannot
tell you how much work to refund. Two invalid requests with the same
reply may have taken different paths.

A source budget denial charges zero source steps and no credit. The
guest still runs the gate. For a matching certified request, take the first
insufficient grant in order and reserve `guest.denialOps.steps`,
`guest.denialOps.cells` or `guest.denialOps.frames`. All three are
[instruction ceilings](../Lorenz/Plugin/Denial.lean). A shortage of
call credits is handled after validation and needs the ordinary
instruction reservation. See the [queue test](../tests/plugin_quote.mjs)
for a worked example. The separate host preflight, staging and callback
costs remain outside these figures.

### Choose an algorithm under both grants

A host can offer interchangeable algorithms with different resource
needs. The [frequency study](../experiments/review/FREQUENCIES.md)
compares building a histogram with scanning the events once per query.
At 64 events and two queries the histogram has the lower source price.
Only the rescan fits a ceiling of 3,000 guest operations.

```sh
for name in frequencies frequencies-scan
do
  "$l" compile "examples/plugins/$name.lor" "$dir/$name.wasm" --pages 1
done
LORENZ="$l" node --input-type=module - "$dir" <<'JS'
import {readFileSync} from 'node:fs'
import {selectCertified} from './tools/plugin.mjs'
const choices = ['frequencies', 'frequencies-scan'].map(name => ({
  source: 'examples/plugins/' + name + '.lor',
  bytes: readFileSync(process.argv[2] + '/' + name + '.wasm')
}))
const plan = selectCertified(choices, [64, 2], [1185, 132, 1, 1], {ops: 3000, pages: 1})
if (!plan) throw Error('no algorithm fits')
const events = Array.from({length: 64}, (_, i) => i % 3)
console.log(plan.index, plan.quote.guest.ops, plan.run([events, [0, 2]]))
JS
```

This selects index 1 with a ceiling of 2,965 and sends `[22,21]`.
`selectCertified` takes candidates, reader lengths, the four grants
followed by any scalar words, and optional guest limits. Limits can
name `ops`, `pages`, `bytes`, `locals`, `stack`, `control` and guest
`frames`. Each candidate may include an `options` array of checker
arguments. The host supplies trusted sources and options. It must also
establish that these algorithms are interchangeable for its application.
Matching signatures alone cannot establish that property.

The host certifies every candidate against its source. An invalid
certificate or incompatible signature throws. For these lengths and
words it filters by steps, cells, source frames and the guest limits,
then picks the first remaining candidate with the smallest guest
operation ceiling. An empty selection returns `null` before instantiation.
Otherwise only the winner gets guest memory. Each `plan.run(input, publish)`
uses a fresh copy of the original grant. Zero credits still permit
validation. No guest reply or callback exception triggers another attempt.
Certification, selection and host callbacks are outside the guest meter.

## Set a portable price

```text
use "decode-frame.lorlib";
plugin decodeFrame upto 4096 budget steps 8*n + 7 width n
  publish with quota(Calls);
```

A nested scan needs a quadratic budget, written like `budget steps 15*n*n + 13*n + 5 width n`.

`upto` bounds **each** input length in words. The optional `budget` fixes
the pass and scratch ceilings the client is willing to reserve.
Omitting it uses the provider's published amounts, including any
[reader-specific prices](Stream.md#reading-prices). In a uniform price
`n` is the **maximum** actual reader length. The plugin requires

- the pass ceiling, any client test and four steps for dispatch,
  the flag test, a split attempt and the invocation,
- the **sum** of actual reader lengths in cells plus the width ceiling for scratch,
- one frame.

To fix the gate in individual lengths, name the readers after the
stream name in the client. Bind each array reader in argument order.
The destination and word arguments are omitted.

```text
plugin payout(batch, policy) upto 512
  budget steps 21*len(batch)*len(batch) + 10*len(batch)*len(policy) + 37*len(batch) + 27
  width len(batch) publish with quota(Calls);
```

These names belong to the client. A replacement can rename the
stream's readers. For a price involving `len` the provider must publish
that metric in reader lengths and each of its coefficients must fit.
A uniform client budget can still cover a price in reader lengths.
The [queue monitor](../experiments/review/monitor/README.md) demonstrates
why this matters when a caller tries a cheaper report on denial.

Zero credits still permit a funded pass. The [source model](../Lorenz/Plugin/Entry.lean)
splits one unit from the host's `Calls` quota only on a valid result.
The amount belongs to this invocation. For a shared allowance across
requests, the host passes the remaining amount to the next invocation.
`--allow Calls=1` permits a target with at most one call. On a source
run `--allow` caps the supplied grant.

The public quote is sufficient for every input of those lengths. It can
be larger than actual work. Use `trace` to see both the realized Lorenz
charges and the modeled target work on one input.

```sh
"$l" trace "$src" 42,0,0,7,0,1 59 12 1 1
```

Here the source uses 46 steps, nine cells and one frame. The complete
pass needs a grant of 59 steps and 12 cells under this policy. The
selected binary executes 203 instructions. Denial still executes the gate
instructions even though it has zero source charge.

## Select and trace a build

`compile` and `target` try the reference plan, checked scalar and
branch simplifications, and a plan that combines matching writes using
`select`. For a computed repeat, a [checked countdown](../Lorenz/Plugin/Countdown.lean)
can replace the static cursor and the separate test of the remaining
count. The compiler checks the initial word bound and rechecks that
the body preserves the private counter.

The [instruction meter](../Lorenz/Plugin/InputCost.lean) also tracks
which locals are bounded by reader lengths. If a countdown starts at
`min(count, len(history))`, it can execute at most `len(history)`
visits. The meter uses the limit at deployment and each reader's
length for a request. A pipeline may use a proved upper bound on
an intermediate length. A write on just one branch can invalidate
the old bound. These proofs tighten the guest instruction ceiling
without changing code or admission. For the ten-reading sensor,
`--lengths 10 --words 10,10,10,2,10,4` certifies 10,692 guest
instructions. The source reservation is still 6,070 steps.

For two to eight literal visits, the compiler can [expand](../Lorenz/Plugin/Unroll.lean) a body
without nested loops, up to 512 syntax nodes after copying. It keeps
one exit around the copies so a `break` skips the remaining visits.
Plans are ranked by the chosen cost (`--min ops` by default). The
remaining costs break ties, starting with operations
and bytes. Use `--baseline` to reproduce the reference bytes. The source
gates are identical. Every generated module must
pass the independent instruction reader. If none fit, the search
has only ruled out the plans it tried.

For up to three stages the [search](../Lorenz/Plugin/Pipeline/Choices.lean)
tries every combination of the eligible implementations. For longer
pipelines it merges duplicate bodies at each position, then tries at
most 32 combinations. This includes uniform choices and mixed choices
based on estimated helper costs. The checker always prices and rereads
the complete module before accepting it.

Each helper combination can use an inline gate or a gate with shared
locals. Use `--min locals` to favor the smaller local count. For example,
the counted top-k module uses 29 locals and 828 bytes by default,
or 28 locals and 935 bytes with `--min locals`. The reference build
uses the inline gate when it fits the expression limits, otherwise it
computes shared widths. Both forms decide the same source grant.

```sh
"$l" compile "$src" "$dir/reference.wasm" --baseline
"$l" trace "$src" --wasm "$dir/reference.wasm" 42,0,0,7,0,1 59 12 1 1
"$l" trace "$src" --wasm "$dir/read.wasm" 42,0,0,7,0,1 59 12 1 1
```

The reference uses 226 operations here. The selected version takes 203.
Both send `[42,0,7]`. `trace --wasm` first checks that the supplied module
implements this source. With no module, `trace` follows the default build.
For a different provider, pass the same `--replace` to each command.

A smaller module can need more stack. The selected decoder uses four
operand slots and 307 bytes. Add `--stack 3` and the compiler keeps
a branch, yielding 312 bytes. The two modules have the same operation
ceiling. The [comparison](../experiments/review/OPTIMIZE.md) includes a
case where `--min bytes` and `--min ops` choose different instructions for
the same conditional.

For the [integer encoder](../examples/plugins/varint.lor), a 350-byte
limit keeps the 308-byte loop. A 350,000-instruction deployment limit
selects a 443-byte expansion. Both builds reserve 77 steps, six cells,
one frame and one call for a single input word. Both send `[229,142,38]`
for 624485. No current plan fits both limits together.

```sh
integer=examples/plugins/varint.lor
"$l" compile "$integer" "$dir/tiny.wasm" --bytes 350
"$l" compile "$integer" "$dir/fast-int.wasm" --ops 350000
node tools/plugin.mjs "$dir/tiny.wasm" 624485 77 6 1 1
node tools/plugin.mjs "$dir/fast-int.wasm" 624485 77 6 1 1
```

## Change the provider without editing the client

```sh
old=examples/plugins/decode-frame.lorlib
new=examples/plugins/decode-frame-fast.lorlib
"$l" check "$new" --against "$old"
"$l" relink "$src" "$old" "$new" --same
"$l" compile "$src" "$dir/other.wasm" --replace "$old" "$new" --same
"$l" certify "$src" "$dir/other.wasm" --replace "$old" "$new" --same
node tools/plugin.mjs "$dir/other.wasm" 42,0,0,7,0,1 59 12 1 1
```

Both binaries deny at 58 steps and accept at 59. Without the client's
fixed budget, the replacement's `7*n+7` pass would already allow
a call at 53 steps. Resource compatibility preserves admission.
It need not preserve denial, validation or the payload. Here `--same`
proves matching gates and offers. The [framing proof](../Proofs/Frames.lean)
also establishes what both decoders compute, including on invalid inputs.

For a given input and arguments there is an exact test at the source
level. Run both providers with one credit and an accepting host at the
original client's quote. Repeat at the replacement's quote if it differs.
If status and attempted payload match in both comparisons, they match at
**every** source budget, credit count and host reply for this input.
[The proof](../Lorenz/Plugin/Publication.lean) uses the fact that the
probe distinguishes budget denial, invalid input and every valid payload,
including an empty one. It covers neither other inputs nor scratch contents.
Use a simulated host for the probes. Quotes outside the i32 range require
the source model.

| Decoder | Bytes | Worst ops up to 4,096 words | Ops on the six-word sample | Peak control depth |
| --- | ---: | ---: | ---: | ---: |
| Original | 307 | 135,215 | 203 | 5 |
| Replacement | 307 | 127,023 | 215 | 5 |

The second decoder tests for an escape first. It saves a comparison
on the longest path and adds one on ordinary nonzero words. Recheck
target caps on every replacement.

The [two fixed modules](../Proofs/ReceiveBytes.lean) are checked by
Lean's kernel against the client and each provider text. The
[receive proof](../Proofs/Receive.lean) covers both for every wire,
allowance, quota and host response. A call carrying `payload` occurs
if and only if the request is funded, a credit is available and the
wire is exactly `frame payload`. Even when earlier scratch contents
differ, the two modules agree on status and attempted payload.
`Replay.bounded` applies the machine limits in the table to every path.
Run `lake build Proofs.Receive` to check the proof and
`lake env lean --run tests/Plugin.lean` to compare fresh compiler output
with the checked bytes.

### Require identical behavior on every input

Use `relink CLIENT OLD NEW --same` when the client needs both admission
and publication to stay the same. For example, commute both sums in
the [codec library](../lib/codec.lorlib) and rename its state variable.
Compile, certify and run the original two-stage client.

```sh
both=examples/plugins/delta-roundtrip.lor
codec=lib/codec.lorlib
other="$dir/reordered.lorlib"
sed -e 's/previous + sample/sample + previous/' \
    -e 's/previous + delta/delta + previous/' \
    -e 's/previous/last/g' "$codec" > "$other"
"$l" relink "$both" "$codec" "$other" --same
"$l" compile "$both" "$dir/same.wasm" --replace "$codec" "$other" --same
"$l" certify "$both" "$dir/same.wasm" --replace "$codec" "$other" --same
LORENZ="$l" node tools/plugin.mjs "$dir/same.wasm" 1,8,4 72 9 1 1 2 2 \
  --certify "$both" --replace "$codec" "$other" --same
```

Expect `[1,8,4]` and one credit spent. One `--same` requires a proof
for **each** `--replace`, in order. It compares admission in both
directions. A cheaper provider may need the client to pin its original
budget. The [agreement proof](../Lorenz/Plugin/Agreement.lean) then
covers every input of the declared arity, budget, credit count and host
reply. A denial, an invalid result and an offer of an empty list remain
distinct. [Separate compilation](../Lorenz/Plugin/Substitution.lean)
preserves status and attempted payload. Each build has its own guest
costs, scratch contents and target limits.

The [comparison](../Lorenz/Stream/Correspondence.lean) handles a
single forward scan over one reader, with register initialization,
assignments, word tests, and **zero or one** emission per visit.
A visit can change state after emitting. The [visit proof](../Lorenz/Stream/Event.lean)
distinguishes an absent output from an emitted zero. The word solver
checks initial register values, then compares the optional output and
next state on a shared input. Induction extends the result to the
whole array. The final validity tests must agree in related states.

Corresponding registers follow the parameter and initialization order.
Temporaries must be assigned before use on all paths. The initial
comparison allows 32,768 block and expression nodes per side. The
symbolic check tracks up to 64 carried words including the reader length.
An unchanged stage with nested loops, indexed reads or several readers
can also pass by [direct comparison](../Lorenz/Stream/Identity.lean)
of the resolved code. This shortcut requires primitive scalar expressions.
Two calls to a private helper with the same name can compute different
results.

For [read-only array calls](#call-a-read-only-array-function), the
[comparison](../Lorenz/Loan/Alpha.lean) follows the resolved functions
and any nested calls. Private bindings can change names if each use
still refers to the corresponding binding. The caller must use the same
reader and destination. All the array calls in one stage share 32,768
checks, including lookups through earlier bindings. The [tests](../tests/plugin_queries.py)
accept a renamed search library and reject changing `<` to `<=`, even
though both searches have the same price.

Unsupported shapes, exhausted analysis limits and unproved
equalities all stop `--same`. Failure alone does not show that the
providers disagree.

For example, swap just the decoder in the [framed payout](#pass-a-decoded-batch-directly-to-a-validator).
The payout stage still reads the same independently supplied policy.

```sh
"$l" relink examples/plugins/framed-payout.lor "$old" "$new" --same
```

For a concrete failure, replace `set previous = delta;` in the decoder
with `set previous = previous;`. Every empty and one-word test still
agrees. [The regression](../tests/plugin_same.py) finds 1,296 different
results in 1,364 short round trips. Both providers have the same price.
The checker cannot establish equal state for the next visit.

## Boundary and current limits

All parameters and results use unsigned 32-bit words. One reader
keeps the original `run(n,steps,cells,frames,calls,...words) -> i32`.
A module with `k` readers for `k > 1` exports `run` followed by its count,
such as `run2(n0,steps,cells,frames,calls,n1,...words)`. Extra lengths
come before all word parameters. The JavaScript `load` wrapper accepts
a flat vector for one reader and an array of vectors for more than one.
Use `load(bytes)([batch, policy], [1369, 16, 1, 1, 4400], publish)` for
the payout example.

Each reader starts at four times the sum of all preceding capacities
in the fixed, exported `memory`. Scratch follows the last reservation.
For a common limit, reader `i` starts at byte `4 * i * limit`, counting
from zero, and scratch starts at `4 * k * limit`. With multiple passes,
the immutable i32 global `scratch` gives the byte offset of final output.
Interpret it as unsigned. The two buffers fit the largest odd-numbered
and even-numbered outputs respectively. The scalar layout also reserves
at least one input stride for the first buffer. With a tuple either
buffer can have zero width. Only the initialized reader prefixes
and the required scratch count toward the source reservation. The target
page bill covers every reserved region in full. The only import
is `lorenz.publish(byteOffset,wordCount) -> i32`. A zero reply refuses.
The [Node host](../tools/plugin.mjs) runs a copy of the admission
instructions in a separate Wasm function without memory or imports
before staging data. This extra work belongs to the host. The actual
guest checks its own gates on every invocation, including denial.
The host checks the output interval, spends a credit before invoking
the synchronous callback and prevents reentry on the same instance. A fresh instance is unnecessary.
Stage the next input explicitly. Unused memory can retain old data.
The trusted host can see scratch on invalid input. Only the length
passed to `publish` identifies the current attempted payload.

A callback must return a synchronous Boolean. Returning `false` gives
status 3. Throwing or returning any other type aborts guest execution.
The Node API then throws a `PublicationError` with the original `cause`
and a frozen `receipt` containing `status: null`, the attempted `sent`
payload, `spent: 1` and the remaining credit count. A downstream error
can carry a separate receipt in the cause chain. The callback may have
performed a side effect before throwing. Never treat the exception as
evidence that it is safe to retry. Errors before a callback, such as a
mismatched input length, have no such debit. Asynchronous callbacks
are unsupported. The Lean host model assumes a total Boolean reply.

`load` assumes the caller already certified these exact bytes against
the intended source and caps. For submitted bytes, use
[`loadCertified`](#check-the-guest-budget-for-one-request). Bounds cover guest instructions, memory pages,
locals and stack resources. They exclude input staging, compilation,
instantiation, host work and scheduling. A call credit limits attempts.
A host that needs a deadline must enforce its own.

This target supports single-reader scans, zip and merge in any nesting
order, along with word parameters, linked scalar helpers, local
assignments, conditionals, checked indexed reads, emissions and pending
updates. Read-only array calls can use the [search subset](#call-a-read-only-array-function).
A function with `finish` or `update` uses one extra local for
the output checkpoint. Both gates accept sums, products, `bits(n)`
and the bit length of an individual reader length. The
compiler also handles maxima inferred from branches. For example, a
stream that copies the input or emits two words needs `n + max(n, 2)`
cells. A [checked crossing](../Lorenz/Loan/Crossing.lean) lets the guest
choose the larger arm by comparing the length with 2. When the checker
cannot find a single switch, the guest compares the two values. A
[bit length](../Lorenz/Plugin/Depth.lean) takes five tests even for zero.
The guest checks length before evaluating either price. A pipeline can
[save a private width](../Lorenz/Plugin/Pipeline/Price.lean) once and
reuse it in later calculations. It can also save the maximum space used
by adjacent stages. Each expression still has limits of 32,768 nodes
and depth 512. The assignments count toward the local and guest
instruction limits. A step refusal skips assignments needed only by
the cell check when they follow the last local used by the step price.
The reader checks the order and operands in the submitted bytes. It
also accepts the earlier layout that computes both groups up front.
The denial ceilings reflect the actual layout.
The input, scratch and 32-bit step ceiling must fit at the declared
limit. General owning pools are outside this open target. A closed
pool still uses its [receipt ABI](Compiler.md). For larger inputs,
[pass files or check the CSV limits](#keep-policy-separate-from-the-batch).
Each file's word count must fit an unsigned 32-bit word. The guest
checks the capacities declared by the entry.

[The binary reader](../Lorenz/Plugin/Read.lean) recognizes a structured
instruction grammar guided by the prepared plan. It reads operands
and section sizes from the submitted bytes. It can reject equivalent
binaries using a different loop structure. [The proof](../Lorenz/Plugin/Certificate.lean)
uses the semantics of those instruction sequences and the existing
scalar machine. [The memory proof](../Lorenz/Plugin/Memory.lean) relates the result,
access restrictions and bill in one simulation. [Deployment](../Lorenz/Plugin/Deployment.lean)
starts with the lengths and a flat memory. On admission only each
input prefix must be initialized. A reader load stays within its
initialized prefix. An update can load a scratch word only between the
current checkpoint and output length. It writes to that same position.
Every store stays within the largest scratch prefix the source pass
writes, including discarded segments. Without `finish` the prefix is
exactly the output, even for a rejected frame. Denial needs no initialized words. Old
scratch data cannot influence the result. The [path cost proof](../Lorenz/Plugin/MemoryMeter.lean)
uses those same loads, stores and control decisions. It accounts for
each back edge and exit test actually reached and proves agreement with `trace`.

The correspondence between that model and a real
Wasm implementation is tested separately. Run
`python3 -B tests/plugins.py`, `python3 -B tests/plugin_readers.py`
`python3 -B tests/plugin_update.py`
`python3 -B tests/plugin_files.py`
`python3 -B tests/plugin_delta.py`
`python3 -B tests/plugin_topk.py`
`python3 -B tests/plugin_cap.py`
`python3 -B tests/plugin_caps.py`
`python3 -B tests/plugin_infer.py`
`python3 -B tests/plugin_telemetry.py`, `python3 -B tests/plugin_alarms.py`,
`python3 -B tests/plugin_frequencies.py` and `python3 -B tests/plugin_same.py`
with Node and WABT installed to repeat
the external checks. A separate [Talos and WABT replay](../experiments/compiler/talos/README.md)
checks 1,280 plugin requests across 70 builds, plus 426 [owning
calls](Owners.md) across 16 more. These include both decoders,
all four framed payout combinations, nested indexed reads, counted
loops, updates to pending output, delta coding, top-k selection,
interval searches, packed telemetry reports, alarm packets and both
frequency algorithms.
The external interpreters agree on final locals, ordered memory accesses
and path costs. They share WABT's disassembly step. Node runs the original
binaries and also checks the entire memory page after each framed payout.
