# Run a plugin on new input

Write a [stream](Stream.md) that reads one or more immutable arrays.
A `plugin` declaration says how large the inputs may be and when the
host can receive the output. You can compile it once and supply new
arrays, word arguments and budgets on each call.

Run the blocks in one shell at the root of the [download or source
checkout](../README.md). The download includes the checker. You can
write, price and simulate a plugin with that alone. Use Node.js to
run the WebAssembly examples.

```sh
if [ -f ./lorenz ]; then
  l=./lorenz
else
  l=.lake/build/bin/lorenz
  [ -x "$l" ] || lake build lorenz
fi
dir=$(mktemp -d)
```

## Write a filter

Keep every sample at or above a threshold. The destination comes first,
then the input arrays, then any unsigned 32-bit word arguments.

```sh
filter="$dir/high.lor"
cat > "$filter" <<'LORENZ'
stream keepHigh(mut array out, array samples, word threshold) steps infer {
  for x in samples {
    if x >= threshold { emit out x; }
  }
}

plugin keepHigh upto 4096 accept 1 publish with quota(Calls);
LORENZ
"$l" check "$filter"
"$l" price "$filter" 4
```

A [stream](Stream.md#writing-a-stream) reads its input without changing it.
`steps infer` asks the checker to bound the pass. Each `emit` adds a
word to temporary output. This stream has no return word, so the client
uses `accept 1` to offer the result after every complete pass, even
when the result is empty. The input limit is 4,096 words.

For four samples, `price` asks for 35 steps, eight cells, one frame and
one call credit. Give `run` the input followed by those four grants
and finally the threshold.

```sh
"$l" run "$filter" 3,9,5,7 35 8 1 1 7
"$l" trace "$filter" 3,9,5,7 35 8 1 1 7
```

Both simulate an accepting host and report `sent=[9,7]`. The trace
shows 31 steps and six cells used. The quote also covers four matches.
Compile the same filter and try a threshold of 10 with Node.js. An empty
offer still costs one call credit. Look for `"sent":[]` and `"spent":1`.

```sh
"$l" compile "$filter" "$dir/high.wasm" --pages 1
node tools/plugin.mjs "$dir/high.wasm" 3,9,5,7 35 8 1 1 10
```

## Try a framed message

The [client](../examples/plugins/receive.lor) imports a [decoder](../examples/plugins/decode-frame.lorlib)
and contains no input data. Build it under a one-page memory limit
and a ceiling of 135,215 guest instructions. `certify` checks the
bytes against the source and both limits.

```sh
src=examples/plugins/receive.lor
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

## Read the receipt

The table covers a single publication. A [backup destination](PluginDelivery.md)
adds a record of attempts. A [lookup](PluginLookup.md) can spend credits
before validation finishes and records each query separately.

| Status | Meaning | Attempted payload | Calls spent |
| --- | --- | --- | ---: |
| 0 | Length or budget denied before the first load | none | 0 |
| 1 | Validation failed | none | 0 |
| 2 | Valid data, no call credit | none | 0 |
| 3 | Host refused | present | 1 |
| 4 | Host accepted | present | 1 |

The host sees an attempted payload only when the guest calls it.
A refusal still spends one credit. Interpret `sent` together with
`status` before treating a result as delivered. For modules supplied by
someone else, [certify the exact bytes in the host](PluginHost.md#bind-a-module-to-input-lengths).

## Write a byte file

Pass one word per input byte and ask the host to create a new file.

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

For larger files, [pack input and output bytes](PluginFiles.md#pack-input-and-output-bytes).
A plugin can filter 32,768 input bytes in one Wasm page.

## Set a portable price

The [framed message client](../examples/plugins/receive.lor) fixes its price
so a [replacement decoder](PluginReplacement.md) has to fit the same budget.

```text
use "decode-frame.lorlib";
plugin decodeFrame upto 4096 budget steps 8*n + 7 width n
  publish with quota(Calls);
```

Two nested full scans can need a quadratic budget such as
`budget steps 15*n*n + 13*n + 5 width n`.

`upto` bounds **each** input length in words. The optional `budget` fixes
the pass and scratch ceilings the client is willing to reserve.
Omitting it uses the provider's published amounts, including any
[reader-specific prices](Stream.md#reading-prices). In a uniform price
`n` is the **maximum** actual reader length. A single stage requires

- the pass ceiling, any client test and four steps for dispatch,
  the flag test, a split attempt and the invocation,
- the **sum** of actual reader lengths in cells plus the width ceiling for scratch,
- one frame.

For six input words the decoder asks for `8*6 + 7 + 4 = 59` steps.
Its six input cells and six scratch cells explain the grant of 12.

To fix the gate in individual lengths, name the readers after the
stream name in the client. Bind each array reader in argument order.
Omit the destination and word arguments, as in this [payout client](../examples/plugins/payout-lengths.lor).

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

## Choose a guide

Each stage can be a stream or a [mutable scan](PluginScans.md#reuse-an-in-place-scan-on-new-data).
By default a nonzero return word means acceptance. The [client can set
its own test](PluginPipelines.md#choose-what-a-return-word-means).
If every stage accepts and a `Calls` unit remains, the guest
tries to publish the final output. A refusal can pass the offer to a
named backup. The gates, scans, loads, stores and calls run in WebAssembly.

| Task | Guide |
| --- | --- |
| <a name="filter-records-in-one-scan"></a>Extract CSV columns, filter records or count keys | [Byte and word files](PluginFiles.md) |
| <a name="reuse-an-in-place-scan-on-new-data"></a><a name="zip-or-merge-two-inputs"></a>Reuse a codec, repeat, stop early, zip or merge | [Array scans](PluginScans.md) |
| <a name="keep-policy-separate-from-the-batch"></a>Validate a batch against a policy and frame a reply | [Pipelines](PluginPipelines.md) |
| <a name="read-a-table-by-index"></a><a name="call-a-read-only-array-function"></a>Look up positions or call a search library | [Table queries](PluginQueries.md) |
| Group input into records and emit named fields | [Record views](PluginRows.md) |
| Query a large host table before publishing | [Typed replies](PluginLookup.md) |
| Offer a packet to a backup after refusal | [Named callbacks](PluginDelivery.md) |
| Select the largest readings or limit a packet | [Report sizes](PluginWidth.md) |
| <a name="choose-an-algorithm-under-both-grants"></a><a name="check-the-guest-budget-for-one-request"></a>Bind inputs, budget a queue or select an algorithm | [JavaScript host](PluginHost.md) |
| <a name="select-and-trace-a-build"></a><a name="boundary-and-current-limits"></a>Compare builds, limits and proofs | [WebAssembly compiler](PluginCompiler.md) |
| <a name="require-identical-behavior-on-every-input"></a><a name="change-the-provider-without-editing-the-client"></a>Check compatibility or require identical behavior | [Provider replacement](PluginReplacement.md) and [fitting a budget](Fit.md) |

To compile a procedure that owns and grows its array, see
[Compile an owning procedure](Owners.md). That interface publishes a
suffix or a complete replacement with the exact procedure receipt.
