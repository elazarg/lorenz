# Counting keys under a million guest instructions

[Histogram](../../examples/plugins/histogram.lor) publishes one bin for
each input position. Key `k` increments bin `k` if it exists. For example,
`[2,0,2,9]` gives `[1,0,2,0]`. The [rescan control](rescan.lor) computes
the same result with a fresh scan of the keys for each bin. It uses
`n²` inner visits, even when every key is identical.

The [byte histogram](bytes.lor) counts frequencies in a byte file. It
starts with 256 zero bins, even for empty input. A failed update stops
the scan and rejects the whole input without publication.
For example, `[0,256,0]` is invalid. The last zero cannot mask the miss.

Run `python3 -B experiments/histogram/compare.py` from the checkout root
with a built Lorenz CLI, Node and WABT's `wasm2wat`. An optional final
argument selects another Lorenz executable. Each deployment must fit
one Wasm page. The test also requires fewer than 1,000,000 guest
instructions for either update program and checks that the same limit
rejects the rescan.

## Certified limits

At 4,096 keys both variable-size histograms reserve 8,192 cells. Reading
and updating one bin per key brings the guest ceiling down from
335,695,921 instructions to 245,813. With a separate limit of 999,999
instructions per request, the rescan still qualifies at 222 keys and
fails at 223.

Steps and cells give source grants at 4,096 keys. Bytes and pages
refer to the compiled module. The last two columns bound guest instructions
for this length and for every supported length through 8,192 respectively.
Host costs are excluded.

| Program | Steps | Cells | Bytes | Pages | Ops cap at 4,096 | Deployment cap |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Rescan | 117,481,481 | 8,192 | 298 | 1 | 335,695,921 | 1,342,480,433 |
| Update | 53,258 | 8,192 | 323 | 1 | 245,813 | 491,573 |
| Byte bins | 49,930 | 4,352 | 324 | 1 | 164,405 | 324,149 |

### Measured on 64 keys

| Program | Guest ops | Loads | Stores |
| --- | ---: | ---: | ---: |
| Rescan | 84,337 | 4,160 | 64 |
| Update | 3,893 | 192 | 128 |
| Byte bins | 7,157 | 128 | 320 |

The [independent meter](../../tests/plugin_meter.py) counts instructions,
word loads and word stores for eight repetitions of `[0,1,0,3,2,5,1,0]`.
Updating reads the keys twice, once to initialize the bins and once to
count. Each of the 64 updates reads and rewrites one bin. The fixed-size
version initializes more bins but needs only one pass over the keys.

Node checks the full 4,096-word payload against Python's `Counter` on
sixteen repetitions of the bytes 0 through 255. Only Node executes the
large rescan. On smaller cases the script also compares source traces
with the meter, including out-of-range keys, one-unit shortfalls,
missing credit and host refusal.

## Replaying indexed changes

Run `python3 -B experiments/histogram/replay.py` to measure the full
`trace` command, including startup and formatting, on repeated updates
to the first or last bin. Supply `--previous PATH` for a Lorenz
executable built at `a0b98de`. The script compares complete replies,
including both source and target charges, before reporting medians.

The earlier interpreter kept the newest word at the head of a list.
Replacing the first bin traversed the whole list on each update. The
[output buffer](../../Lorenz/Stream/Sink.lean) now uses an array in
delivery order. The [meter](../../Lorenz/Plugin/Meter.lean) computes
the expression cost before changing the state so that an old reference
need not force an array copy.

In a five-run comparison with other builds running, 4,096 updates to
bin zero fell from 1,092 ms to 26 ms. At 8,192 they fell from 4,423 ms
to 32 ms. The last bin was already cheap on a list. At 8,192 its
measured median increased from 40 ms to 76 ms. The reason to switch
is the cost of an arbitrary update. These are interpreter measurements
and depend on the workload and scheduling. Neither the certified Wasm
bytes nor their instruction count depends on the representation.
