# What do merge and zip save?

From the checkout root, run `python3 -B experiments/traversal/compare.py`
with a built Lorenz CLI and WABT's `wasm2wat`. An optional final argument
selects another Lorenz executable. The script prints the tables below.

Each program compiles once with a one-page limit. The script certifies
those bytes at each pair of reader lengths and checks the published words
against Python sorting or interleaving. **Steps and cells** are source
reservations. **Bytes** gives the module size. **Guest cap** is the
certified instruction ceiling at those lengths. The last three columns
count executed guest instructions, word loads and word stores with the
[independent meter](../../tests/plugin_meter.py). Host costs are excluded.

* [Merge](../../examples/plugins/merge.lor) combines two sorted streams.
  The [per-reader replacement](merge-priced.lorlib) prices the same body
  using the sum of the lengths instead of twice their maximum. Two ordinary
  scans can [look up the heads](merge-probe.lor) each time or
  [cache them](merge-cached.lor) and refresh the one just consumed.
* [Interleave](../../examples/plugins/interleave.lor) zips two mono channels
  for their shared duration. The [ordinary scan](interleave-probe.lor)
  looks up each right sample by position and breaks on the first miss.
  The direct zip's guest cap follows the shorter length even when its
  source reservation follows the longer one. The [per-pair
  client](../../examples/plugins/interleave-lengths.lor) uses the same
  provider with `min(len(left),len(right))` in both prices. This costs
  25 bytes and ten guest instructions. It releases the unused step
  and scratch reservations for either orientation of an unequal pair.

The full left reader holds odd words from 1 to 8,191 and the right holds
even words from 0 to 8,190. Each short reader keeps only its middle sample,
4,095 on the left or 4,096 on the right.

## Reader lengths 4,096 and 4,096

| Program | Steps | Cells | Bytes | Guest cap | Guest ops | Loads | Stores |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Merge | 57,351 | 16,384 | 337 | 376,886 | 376,886 | 16,383 | 8,192 |
| Per-reader merge | 57,351 | 16,384 | 346 | 376,892 | 376,892 | 16,383 | 8,192 |
| Probe heads | 139,276 | 16,384 | 604 | 417,865 | 417,856 | 24,575 | 8,192 |
| Cache heads | 180,250 | 16,384 | 597 | 401,509 | 401,495 | 16,384 | 8,192 |
| Interleave | 24,583 | 16,384 | 300 | 151,614 | 151,614 | 8,192 | 8,192 |
| Per-pair interleave | 24,583 | 16,384 | 325 | 151,624 | 151,624 | 8,192 | 8,192 |
| Probe partner | 49,161 | 16,384 | 315 | 188,475 | 188,475 | 8,192 | 8,192 |

## Reader lengths 1 and 4,096

| Program | Steps | Cells | Bytes | Guest cap | Guest ops | Loads | Stores |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Merge | 57,351 | 12,289 | 337 | 188,516 | 165,995 | 6,146 | 4,097 |
| Per-reader merge | 28,686 | 8,194 | 346 | 188,522 | 166,001 | 6,146 | 4,097 |
| Probe heads | 69,661 | 8,194 | 604 | 209,020 | 190,588 | 10,243 | 4,097 |
| Cache heads | 98,350 | 8,194 | 597 | 209,044 | 209,030 | 8,194 | 4,097 |
| Interleave | 24,583 | 12,289 | 300 | 99 | 99 | 2 | 2 |
| Per-pair interleave | 13 | 4,099 | 325 | 109 | 109 | 2 | 2 |
| Probe partner | 21 | 4,099 | 315 | 105 | 105 | 2 | 2 |

## Reader lengths 4,096 and 1

| Program | Steps | Cells | Bytes | Guest cap | Guest ops | Loads | Stores |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Merge | 57,351 | 12,289 | 337 | 188,516 | 174,187 | 6,146 | 4,097 |
| Per-reader merge | 28,686 | 8,194 | 346 | 188,522 | 174,193 | 6,146 | 4,097 |
| Probe heads | 69,661 | 8,194 | 604 | 209,020 | 190,588 | 10,243 | 4,097 |
| Cache heads | 81,970 | 8,194 | 597 | 192,664 | 192,650 | 8,194 | 4,097 |
| Interleave | 24,583 | 12,289 | 300 | 99 | 99 | 2 | 2 |
| Per-pair interleave | 13 | 4,099 | 325 | 109 | 109 | 2 | 2 |
| Probe partner | 49,161 | 12,289 | 315 | 188,475 | 116 | 3 | 2 |
