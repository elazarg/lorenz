# Ask the host for a word

The [allowance plugin](../examples/plugins/allowance.lor) checks payments
against a policy table that can be much larger than guest memory. A
payment is a pair of words, the payee and a positive amount. The caller
also supplies the expected batch total. This plugin produces a report.
It never transfers funds. The [record version](PluginRows.md#label-an-output-and-look-up-a-field)
uses field names for the key and response slot.

```v
use "allowance.lorlib";

plugin groupPayments upto 512
  lookup limits stride 3 key 0 into 2 upto 256
  then reportAllowance
  publish with quota(Calls);
```

1. [`groupPayments`](../examples/plugins/allowance.lorlib) checks the whole
   batch, including the total, before revealing any keys. It combines
   repeated payees in first-appearance order and emits one three-word
   record per payee, `[id,total,0]`.
2. The guest calls `limits(id)` and replaces field 2 with the returned
   limit. Field numbers start at zero.
3. `reportAllowance` rejects any amount over the limit. Otherwise the
   guest offers `[id,total,limit-total]` for each payee in one publication.

## Follow a request

Run the shell blocks in order from the [download or checkout](../README.md).
Payee 501 receives 2,500 and 700. A limit of 3,500 leaves 300.

```sh
if [ -x ./lorenz ]; then
  export LORENZ=./lorenz
else
  lake build lorenz
  export LORENZ=.lake/build/bin/lorenz
fi
src=examples/plugins/allowance.lor
wasm=$(mktemp -d)/allowance.wasm
"$LORENZ" compile "$src" "$wasm" --pages 1 --lengths 6 --words 4400
"$LORENZ" trace "$src" --wasm "$wasm" 501,2500,733,1200,501,700 \
  1101 30 1 3 4400 --lookup 501=3500,733=1200
```

The guest asks for 501 and 733, then publishes `[501,3200,300,733,1200,0]`.
This path uses 538 source steps, 18 cells and 1,209 guest instructions.
Each lookup or publication spends one credit from the same `Calls` grant.

| Change to the request | Result | Credits spent |
| --- | --- | ---: |
| Grant 1,100 steps | Budget denied, status 0 | 0 |
| Change the control to 4,401 | Invalid batch, status 1 | 0 |
| Grant just two credits | Both queries succeed, no credit to publish, status 2 | 2 |
| Leave 733 out of the table | Missing key, status 5 | 2 |
| Set 501's limit to zero | Both queries succeed, consumer rejects, status 1 | 2 |
| Add `--refuse` | Host refuses the report, status 3 | 3 |
| Keep the original request | Host accepts, status 4 | 3 |

Inspect `queries` and `attempts` for the calls made before a stop. In
particular, a consumer can return status 1 **after** a successful read.
The simulator treats an unlisted key as missing. Use `733=abort` to
simulate an interrupted call.

## Compare lookup receipts for one message

For a fixed message, scalar arguments and immutable table, try this
comparison with a simulated host. Give each implementation its own
source quote and full call allowance. Refuse every publication. Keep
the source quote and the complete trace, including the replies and
the order of attempted queries and destinations. If the message size
exceeds a capacity, record only the denial.

For example, give the [row policy](../examples/plugins/allowance-rows.lor)
its quote of 577 steps, 24 cells and one frame. The three payments
can need up to four credits, including publication.

```sh
"$LORENZ" run examples/plugins/allowance-rows.lor 501,2500,733,1200,501,700 \
  577 24 1 4 4400 --lookup 501=3500,733=1200 --refuse
```

The run uses three credits and leaves one. At two credits the same
ordered queries finish but the host never sees the report. With 576
steps the guest is denied before either query.

[The comparison theorem](../Lorenz/Plugin/Lookup/Probe.lean) proves that
matching observations are equivalent to matching receipts for every
source grant, credit balance and publication reply on that input and
table. Refusal reveals the backup destinations that acceptance can hide.
Comparing at one large common grant can also hide a changed denial.

The [same trace](../Lorenz/Plugin/Lookup/Subsnapshot.lean) predicts any
subset of the table and any interrupted keys. Stop at the first unpaid
or failed query. A paid failure spends a credit. A different successful
reply requires a new observation. In the
[payment test](../tests/LookupProbe.lean), lowering 733's limit by one
prevents publication.

This is a test at one input. It does not replace `--same`, check import
names, predict instruction counts or authorize a real host call. The
[deployment result](../Lorenz/Plugin/Lookup/Prediction.lean) carries the
prediction over to each certified image in the checked plan model.

## Change the grouping provider

The [second provider](../examples/plugins/allowance-fast.lorlib)
stops counting a payee as soon as it finds an earlier payment to that
payee. The client file and the lookup host stay the same.

```sh
old=examples/plugins/allowance.lorlib
new=examples/plugins/allowance-fast.lorlib
"$LORENZ" check "$new" --against "$old"
"$LORENZ" compile "$src" "$wasm.fast" --replace "$old" "$new" \
  --ops 8000000 --lengths 6 --words 4400
"$LORENZ" trace "$src" --wasm "$wasm.fast" --replace "$old" "$new" \
  501,2500,733,1200,501,700 813 30 1 3 4400 --lookup 501=3500,733=1200
```

The same payload now needs a grant of 813 steps and actually uses
385 steps and 1,013 guest instructions. The [replacement proof](../Proofs/AllowanceFast.lean)
establishes equal queries and publication for every batch and synchronous
host when both grants cover their respective prices. At `n` input words
the new source price is lower by `8*n*n` steps. At 813 steps this batch
would be denied by the original.

The new guest fits an eight-million-instruction ceiling. It needs 894
module bytes and control depth 8. The original needs 881 bytes and depth 7
but has a ceiling of 8,983,956 instructions. See the
[measurements](../experiments/review/lookup/README.md#replacing-the-grouping-pass).

## Bind a snapshot

```sh
node --input-type=module - "$src" "$wasm" <<'JS'
import {readFileSync} from 'node:fs'
import {loadCertified} from './tools/plugin.mjs'

const limits = new Map([[501,3500], [733,1200]])
const run = loadCertified(readFileSync(process.argv[3]), process.argv[2],
  [6], ['--words','4400','--pages','1','--request-ops','2234'])
const {steps,cells,frames,calls} = run.quote.source
const receipt = run([501,2500,733,1200,501,700], [steps,cells,frames,calls,4400], {
  limits: id => limits.get(id) ?? null,
  publish(report) { console.log(report); return true }
})
console.log(receipt.queries, receipt.spent, receipt.remaining)
JS
```

The host provides a stable snapshot throughout the call. Return a
synchronous unsigned 32-bit number or `null`. Zero and 4,294,967,295
are both values. The loader calls and charges for each record, even
for repeated keys. If the answer to a repeated key changes, the callback
throws or an answer is invalid, the loader raises `LookupError` before
publication. See `error.receipt` for the interrupted attempt. The next
request can use a fresh snapshot. Publication errors also keep the query
log. The host must bound its own work and keep guest memory unchanged
during callbacks.

## Apply the rule to another program

Put one `lookup` after the first producer and before `then`. The guest
rejects an incomplete record or an oversized list before calling the
host. Each record causes at most one query. The producer decides which
keys to emit and whether to remove duplicates. A missing value stops
the scan. The reply can overwrite the key itself. Later passes see the
filled prefix and can [publish to a backup](PluginDelivery.md).

The deployment in this example fits one page for all 512 input words.
It can spend up to 256 credits on lookups and one on publication.
For six words the producer reserves 12 output words. At most four
complete records fit, so the request quote is five credits and 2,234
guest instructions. The source gate adds one step for the shape check
and four per possible record. Here that adds 17 steps, bringing the
total to 1,101. Only executed work is charged.

For a handoff of at most `w` words, the lookup reserves
`1 + 4 × min(limit, floor(w / stride))` steps. A checked word argument
can reduce `w`. Without that argument the quote covers all its values.

The [compiled proof](../Proofs/Allowance.lean) and
[policy theorem](../Proofs/AllowancePolicy.lean) cover all inputs and
snapshots under these assumptions. A [comparison with a second
reader](../experiments/review/lookup/README.md#asking-the-host-for-limits)
shows how moving key selection into the host changes the resource bill.
