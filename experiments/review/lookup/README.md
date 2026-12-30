# What does a checked table lookup buy?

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
