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

| Quantity | Scan | Checked index |
| --- | ---: | ---: |
| Steps reserved | `14*t*q + 9*q + 11` | `6*q + 11` |
| Cells reserved | `t + q + t*q` | `t + 2*q` |
| Wasm bytes | 359 | 291 |
| Pages | 1,025 | 1 |
| Guest operation ceiling | 369,229,891 | 135,227 |
| Operand stack / control depth | 4 / 5 | 3 / 3 |

The scan's width check allows one write per table visit. It misses the
fact that every write is followed immediately by a break. That explains
the large page reservation. Both programs actually write the same number
of words, one per hit. A better width analysis could recover this space
for the scan. It could not remove the repeated loads.

```sh
lake build lorenz
python3 -B experiments/review/lookup/check.py
python3 -B tests/plugin_lookup.py
```

Compile and certify both modules before generating requests. Each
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

There is one case in which the scan reserves fewer cells. With an empty
table and 64 requests it reserves 64, while the indexed program reserves
128. The published indexed width makes no assumption about the table.
Both use 64 cells. The two programs were tested independently because
the indexed width exceeds the scan's published width for this case.
