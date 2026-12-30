# Bound a report by a word argument

Ask for the largest `k` readings, [limit a packet](#limit-the-size-of-a-reply)
or [rank changes in a signal](#pass-sensor-readings-through-six-stages).
With `width <= arg(i)` a client can reserve space using a word supplied
before the first read. Compare two clients for the same calculation.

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

## Price the count supplied by the caller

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
For `price`, omitting it gives an upper bound for all words. A grant
smaller than that bound may still succeed. For a [JSON quote](PluginHost.md#read-a-quote)
with an argument-dependent width, `--words` is required.

## Limit the size of a reply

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

## Pass sensor readings through six stages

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
the host sees one offer of `[13,8]`. With 29 cells the gate denies the
same request before reading the samples. The reservation must also cover
inputs without missing readings.
