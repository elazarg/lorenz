# Query a table and fit the result in one page

Start with [indexed reads](#read-a-table-by-index), then call a
[library search](#call-a-read-only-array-function) for each pair of
endpoints. Set [separate reader limits](#give-each-reader-its-own-capacity)
to fit a large table, short query lists and a report in one page.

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

## Give each reader its own capacity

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

## Publish an interval report on one page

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
