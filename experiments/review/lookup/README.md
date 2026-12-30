# What does a checked table lookup buy?

For a policy too large to stage, see [asking the host for limits](#asking-the-host-for-limits).

The [plugin](../../../examples/plugins/gather.lor) takes a table and a
list of requested positions. It preserves duplicates and order. One miss
invalidates the whole request. With no requests it can publish an empty
list, even for an empty table.

The measurements use `--baseline` to preserve the original instruction
stream. The [optimized builds](../OPTIMIZE.md) follow the same source gates.

The [control](scan.lor) restarts a scan for each request and breaks when
the cursor reaches the requested position. Both have the same 4,096-word
limit on each input. Let `t` be table length and `q` be request count.

| Quantity | Original scan | Same scan with exit proof | Checked index |
| --- | ---: | ---: | ---: |
| Steps reserved | `14*t*q + 9*q + 11` | `14*t*q + 9*q + 11` | `6*q + 11` |
| Cells reserved | `t + q + t*q` | `t + 2*q` | `t + 2*q` |
| Wasm bytes | 359 | 354 | 291 |
| Pages | 1,025 | 1 | 1 |
| Guest operation ceiling | 369,229,891 | 369,229,889 | 135,227 |
| Operand stack / control depth | 4 / 5 | 4 / 5 | 3 / 3 |

The second build changes only the published width from `len(indexes)*len(table)`
to `len(indexes)`. Every write is followed by a break from that table
scan. The [proof](../../../Lorenz/Stream/ExitWidth.lean) establishes that
no visit which reaches the back edge can increase the scratch peak. The
scan needs at most one word per request, regardless of how long it spends
looking. With 4,096 words in each array, the reservation falls from
16,785,408 cells to 12,288. Every load remains. The simpler width gate
saves two guest operations on every admitted request.

```sh
lake build lorenz
python3 -B experiments/review/lookup/check.py
python3 -B tests/plugin_lookup.py
```

Compile and certify all three modules before generating requests. Each
unchanged binary passed 3,138 Node calls against the same Python
oracle. The tests include the four-word table `[35,17,42,3]` with
positions `[2,0,2]` and the expected publication `[42,35,42]`.
For the larger rows the table and request list have the same size.
All requests in a row target the first word, last word or the first
missing word.

| Case | Scan ops | Index ops | Scan loads | Index loads |
| --- | ---: | ---: | ---: | ---: |
| Four-word sample | 308 | 158 | 10 | 6 |
| First of 64 | 3,331 | 2,171 | 128 | 128 |
| Last of 64 | 92,035 | 2,171 | 4,160 | 128 |
| First of 256 | 13,123 | 8,507 | 512 | 512 |
| Last of 256 | 1,449,283 | 8,507 | 65,792 | 512 |
| Miss at 256 | 1,450,044 | 5,428 | 65,792 | 256 |
| Last of 4,096 | — | 135,227 | — | 8,192 |
| Miss at 4,096 | — | 86,068 | — | 4,096 |

The table uses the [independent meter](../../../tests/plugin_meter.py)
over WABT's listing and checks each cost against `lorenz trace`. For the
4,096-word scan we ran Node and checked the quote, skipping the two
statement-by-statement replays. The final successful indexed case
reaches the certified instruction ceiling exactly. All these counts
exclude staging, compilation and host work.

With an empty table and 64 requests the original scan reserves 64
cells while the other two reserve 128. All three actually use 64.
This is why `steps infer` keeps its previous meaning and the author
chooses which width to publish. Neither width dominates the other.

The [replacement test](../../../tests/plugin_width.py) fixes the second
scan's step price and width in a client. The indexed provider fits both.
They share a one-page limit, a 206-step and 10-cell gate on the sample,
the same one-cell-short denial and the same response to a miss. A client
asking for the second width rejects the original provider's product
price. Remove the `break` and the scan can no longer prove the new width.

## Asking the host for limits

The [allowance plugin](../../../examples/plugins/allowance.lor) checks
a batch of payments against a fixed snapshot of 100,000 payees. It
offers a report of payee, combined amount and unused allowance.
It makes no payments. Staging the entire policy as pairs of words
would take 800,000 bytes before any scratch space.

Run the [comparison](compare.mjs) from the checkout root with Node.js
and a built compiler. Set `LORENZ` to use a different compiler.

```sh
node experiments/review/lookup/compare.mjs
```

The script generates the snapshot locally, compiles each plugin once
under `--pages 1` and certifies those bytes at each input shape. It
checks the actual callbacks, reports and receipts against a separate
JavaScript model using exact integer sums.

* **Guest lookup.** The [first stream](../../../examples/plugins/allowance.lorlib)
  checks complete pairs, positive amounts and the control total before
  requesting anything. It emits one triple per payee in first-appearance
  order. The guest queries `limits` once per triple, filling its last
  slot. The second stream checks caps and subtracts totals. The host
  supplies the values and decides whether to accept the report.
* **Host projection.** JavaScript checks the batch, collects distinct
  IDs, reads their caps and stages just those pairs as a second reader.
  The [payout plugin](../../../examples/plugins/payout-lengths.lor)
  checks the batch and caps and offers pairs of IDs and totals.
  JavaScript computes the remaining allowances in that callback.
  If validation fails or a key is missing, the wrapper stops before
  invoking the plugin.

For `[501,2500,733,1200,501,700]` and control `4400`, the queries are
`501 → 3500` and `733 → 1200`. Both report
`[501,3200,300,733,1200,0]`. Guest lookup records those two reads and
one attempted publication, even on host refusal. The projection receipt
covers only the attempt to publish `[501,3200,733,1200]`. The wrapper
must account for the two reads separately.

### Full batches

Both batches have 512 words and 256 payments of one unit each. One
repeats ID 7 throughout. The other uses IDs 0 through 255. Steps,
cells and Wasm instructions are certified request ceilings. Reads and
debits are observed counts on successful calls. Both reserve one source
frame and one Wasm page. Guest lookup uses two live Wasm activations
for the entry and a helper. Projection needs one.

| Payees | Method | Steps | Cells | Wasm instructions | Snapshot reads | Guest calls spent |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| One | Host projection | 5,534,239 | 1,026 | 8,971,353 | 1 | 1 |
| One | Guest lookup | 5,530,665 | 2,560 | 8,983,956 | 1 | 2 |
| 256 | Host projection | 8,145,439 | 1,536 | 14,715,993 | 256 | 1 |
| 256 | Guest lookup | 5,530,665 | 2,560 | 8,983,956 | 256 | 257 |

Projection uses fewer guest cells in both cases. With one payee it also
has a slightly lower instruction ceiling. With 256 payees the cost of
scanning the projected policy raises that ceiling. Guest lookup can quote
the request from batch length alone. Projection needs the host to count
distinct payees first to obtain its tighter quote. Neither quote includes
the cost of indexing the snapshot, running callbacks or preparing the
readers on the host.

### When the report is withheld

A missing key returns `null` and stops queries immediately with status 5.
A cap of zero is a successful read. Later payees are still queried before
the second stream rejects the report with status 1. Both paths charge the
reads already attempted. A malformed batch makes no queries. The script
also checks a wrapped total, empty input, maximum words, exhaustion before
each call in the sample, and a one-unit shortage in each execution grant.

## Replacing the grouping pass

Reproduce with `python3 -B experiments/review/lookup/fast.py` in a built
checkout. The script checks both libraries against one client, compiles
and certifies each image, and runs the independent payment model. It
also checks a client that explicitly keeps the old public step price.
When WABT is installed it counts instructions independently through
64 input words. Larger rows below come from the Lorenz trace.

| Batch | Original steps | Replacement steps | Original Wasm operations | Replacement Wasm operations |
| --- | ---: | ---: | ---: | ---: |
| 3 payments, 2 payees | 538 | 385 | 1,209 | 1,013 |
| 256 payments, 1 payee | 2,304,591 | 20,802 | 4,016,941 | 38,427 |
| 256 payments, 16 possible payees | 1,999,071 | 147,164 | 3,713,176 | 396,210 |
| 256 payments, 256 payees | 1,987,881 | 1,136,937 | 3,730,066 | 3,206,802 |

The [earlier-match test](../../../Proofs/AllowanceFastScan.lean)
preserves first-appearance order. Repeated payees let the replacement
exit early. Every payee still needs a full scan if all keys are distinct.
These are execution counts. The [two checked prices](../../../docs/PluginLookup.md#change-the-grouping-provider)
are quadratic, and neither bounds the host's implementation of a lookup.
