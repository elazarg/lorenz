# Connect stages with one publication

Use `then` to pass one stage's output to the next and `accept` to
choose which results can proceed. Each stage can also take fresh
readers and word arguments. The last stage can publish the report.
A [lookup](PluginLookup.md) can also request a word from the host
for each record of the first intermediate result.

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

## Choose what a return word means

[Gather](../lib/gather.lorlib) reads positions from a table and returns
a count of misses. A complete selection has count **zero**.
[The encoder](../lib/framing.lorlib) returns the length of the payload.
Zero is a valid length. Both streams can be used unchanged in a
[single client](../examples/plugins/gather-frame.lor).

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

The first call gathers positions 1 and 2, then frames the words `[0,7]`
as `[0,0,7,0,1]`. The second skips the encoder and
spends no credit. The third sends `[0,1]`. [The proof](../Proofs/GatherFrame.lean)
shows that decoding any attempted publication recovers the requested
table positions in order, including repeats. The limit also keeps the
miss count from wrapping to zero.

Write `accept` after a stage's optional `budget`. Use an ordinary word
expression with literals and the returned `result`. The predicate has
no access to provider locals, parameters or helpers. For a stream without
a return word, give a test without `result`, such as `accept 1`.
A nonzero test value accepts. The [charge](../Lorenz/Stream/Accept.lean)
is the expression cost plus one assignment, on top of the provider price.
Here the two tests add four and two steps respectively. Neither changes
the output or scratch width.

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
In a source checkout, run `lake build Proofs.Payout` and
`lake env lean --run tests/Plugin.lean` to check the proofs, compare fresh
bytes and test that difference.

For more readers, use `--reader CSV` for each additional array in
signature order. Use `-` for an empty array. See the [file and CSV
limits](PluginFiles.md#supply-more-than-one-reader) for larger inputs.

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
Each [fallback destination](PluginDelivery.md) adds two steps.
A [lookup](PluginLookup.md) reserves `1 + 4*limit` additional steps
and uses the existing intermediate buffer.
Price the first reader of each later stage at the preceding width ceiling.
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
