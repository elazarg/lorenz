# Process files with a plugin

Read a column from CSV, [keep matching records](#filter-records-in-one-scan),
[pack bytes](#pack-input-and-output-bytes),
[decode integers](#decode-bytes-into-full-words) or [count keys](#update-pending-output). The host can write a new
file only after the whole input has passed validation.

Run the blocks in order from the root of the [download or checkout](../README.md).
Use one shell, Node.js for the host and Python 3 to generate the last input.
Proofs, tests and measurements are in the source checkout. See [plugin basics](Plugins.md)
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

## Extract a column from a byte file

The [column plugin](../examples/plugins/csv-column.lor) takes a
one-based column number and a flag to skip the header. The example
chooses column 2 and skips row 1. Quoted fields can contain commas,
doubled quotes and line breaks. Each selected field ends with a zero
byte, so a line break inside a field cannot split the output.

```sh
csv=examples/plugins/csv-column.lor
csvdir=$(mktemp -d)
"$l" compile "$csv" "$csvdir/column.wasm" --pages 1
printf 'id,name\r\n1,"B,D"\r\n2,C' > "$csvdir/table.csv"
n=$(wc -c < "$csvdir/table.csv")
set -- --bytes "$csvdir/table.csv" "$((77*n+63))" "$((2*n+1))" 1 1 2 1
"$l" trace "$csv" "$@"
node tools/plugin.mjs "$csvdir/column.wasm" "$@" --write "$csvdir/names"
od -An -t u1 "$csvdir/names"
```

Both runs produce `[66,44,68,0,67,0]`, the bytes for `B,D` and `C`
with their terminators. This dialect accepts LF and CRLF and permits
an unterminated final line. It rejects empty files, blank records,
ragged rows, a missing column, bad quoting, NUL and non-byte words.
The entire file must pass before any field reaches the host. Byte
values are preserved without text decoding.

At `n` bytes the plugin asks for `77*n+63` steps and `2*n+1` cells.
One extra cell holds a possible final terminator. Input and scratch
fit one Wasm page at the declared limit of 8,191 bytes. The source
`run` and `trace` commands accept `--bytes PATH` for any plugin.
They check the length of the regular file and the supplied grant
before reading data, with one byte mapped to each word. The source
commands simulate the host response. The Node host performs the write.

## Filter records in one scan

The [pathname filter](../examples/plugins/paths.lor) accepts nonempty
NUL-terminated names, as produced by `find -print0`. It writes each byte
to scratch while remembering the last four bytes of the name. At the
terminator, `finish dst (length >= 4) & (tail == suffix);` keeps the name
and terminator on a match. Otherwise the next name can reuse their space.
An empty name or missing terminator invalidates the entire request.

`.csv` packed in big-endian order is `778269558`. The 12 input bytes below
require `25*n + 17 = 317` steps and `2*n = 24` cells. Use the packed suffix
as the final word argument.

```sh
"$l" compile examples/plugins/paths.lor "$dir/paths.wasm" --pages 1
printf 'a.csv\0b.txt\0' > "$dir/names"
node tools/plugin.mjs "$dir/paths.wasm" --bytes "$dir/names" 317 24 1 1 778269558 --write "$dir/selected"
od -An -c "$dir/selected"
```

The host receives `a.csv` and one NUL. The discarded `b.txt` bytes can
remain in scratch. A checkpoint changes the payload length and offers
no secure erasure.

The [sample filter](../examples/plugins/bursts.lor) uses the same operation
on a subset of [GNU Fortran sequential files](https://gcc.gnu.org/onlinedocs/gfortran/File-format-of-unformatted-sequential-files.html).
Each record has a single byte array between two equal four-byte
little-endian lengths. The filter selects records by the maximum raw
sample and subtracts a background level with a floor of zero.
It rejects split records, malformed lengths and truncated input before
calling the host. Both examples accept up to 8,192 bytes in one Wasm
page. [Reproduce the comparison with rescanning](../experiments/review/FINISH.md).

## Pack input and output bytes

The [larger filter](../examples/plugins/paths32.lor) uses the same
[stream](../lib/paths.lorlib) with room for 32,768 input bytes.
`--packed` puts one byte in each input and scratch cell. Even if
every name matches, the input and output together fit one 64 KiB page.

```sh
paths=examples/plugins/paths32.lor
"$l" target "$paths" --lengths 32768
"$l" compile "$paths" "$dir/packed.wasm" --packed --pages 1 --lengths 32768
printf 'a.csv\0b.txt\0' > "$dir/batch"
"$l" trace "$paths" --wasm "$dir/packed.wasm" --bytes "$dir/batch" 317 24 1 1 778269558
LORENZ="$l" node tools/plugin.mjs "$dir/packed.wasm" --bytes "$dir/batch" 317 24 1 1 778269558 --write "$dir/matches" --certify "$paths" --packed --pages 1
od -An -c "$dir/matches"
```

Both runs select `a.csv` and its NUL. At the maximum length, either
layout asks for 819,217 steps, 65,536 logical cells, one frame and
one publication credit. Both cap the guest at 1,605,684 instructions.

| Layout | Module bytes | Scratch byte offset | Wasm pages |
| --- | ---: | ---: | ---: |
| Words | 326 | 131,072 | 4 |
| Packed | 339 | 32,768 | 1 |

Use `--packed` on `target`, `compile`, `certify` or `trace` for a single-stage
plugin. With `trace --wasm`, omit layout flags because the module
determines the layout. The host accepts `--bytes` files and numeric
arrays with elements in 0–255. It rejects
out-of-range elements on admission and rejects `--u32le` inputs.
The default word layout still widens each input file byte to a word.

Scalar arguments such as the suffix and all arithmetic stay 32-bit.
The checker must prove **every** stored value fits a byte, even when
a later `finish` discards it. For a byte `b`, `(b & 127) + 128` works.
Adding 129 can yield 256. No store can silently truncate that result.
See the [interface](PluginHost.md#the-wasm-interface) and
[verification scope](Verification.md).

## Decode bytes into full words

Use `--byte-input` when the reader contains bytes and the result may
exceed 255. The [decoder](../examples/plugins/unvarint.lor) reads
canonical unsigned LEB128. Each byte contributes seven bits, low groups
first. A high bit means another byte follows. The two bytes `172,2`
represent `44 + 128 × 2 = 300`.

To trace that pair before saving a module, run
`"$l" trace examples/plugins/unvarint.lor 172,2 97 4 1 1 --byte-input`.

```sh
src=examples/plugins/unvarint.lor
"$l" compile "$src" "$dir/read.wasm" --byte-input --pages 1
printf '\254\002\377\377\377\377\017' > "$dir/encoded"
LORENZ="$l" node tools/plugin.mjs "$dir/read.wasm" --bytes "$dir/encoded" \
  307 14 1 1 --write-u32le "$dir/values" --certify "$src" --byte-input --pages 1
printf '\054\001\000\000\377\377\377\377' | cmp - "$dir/values"
node tools/plugin.mjs "$dir/read.wasm" 172,2,128 139 6 1 1
```

The first call writes `[300,4294967295]` as little-endian words.
The second ends mid-record. It returns status 1, publishes nothing
and keeps its credit. Overlong encodings and values above the
unsigned 32-bit maximum also invalidate the whole batch.

The decoder reserves `42*n + 13` steps and `2*n` cells. For 13,104
bytes, the default layout needs two pages and `--byte-input` needs one.
The [round-trip proof](../Proofs/VarintRoundTrip.lean) checks the
encoder and decoder binaries together. Any 2,620 words fit, even at
five bytes each. Longer inputs up to 2,730 words fit when they encode
to at most 13,104 bytes.

A [byte histogram](../examples/plugins/byte-histogram.lor) uses the
same layout. A single page holds 64,512 input bytes followed by
256 word counters. A counter can hold the whole input length.

## Update pending output

The [histogram](../examples/plugins/histogram.lor) emits one zero
per key, then increments the bin at each in-range key with
`update bins[x] as count = count + 1 into hit;`. This client ignores
misses. The [byte histogram](../experiments/histogram/bytes.lor)
starts with 256 bins and rejects a miss. Both use the same
[update rule](Stream.md#pending-output).

```sh
hist=examples/plugins/histogram.lor
"$l" compile "$hist" "$dir/hist.wasm" --pages 1 --ops 500000
"$l" certify "$hist" "$dir/hist.wasm" --lengths 4096 --request-ops 250000
node tools/plugin.mjs "$dir/hist.wasm" 2,0,2,9 62 8 1 1
node tools/plugin.mjs "$dir/hist.wasm" 2,0,2,9 62 7 1 1
```

The first request sends `[1,0,2,0]`. The second falls one cell short
and is denied before any access. At 4,096 keys the
[comparison](../experiments/histogram/README.md) gives the scan per bin
a ceiling of 335,695,921 instructions. Indexed updates need 245,813,
using the same 8,192 cells. The deployed limit is 8,192 keys.

The [source proof](../Proofs/Histogram.lean) shows that a pass
costs exactly `13*n + 6` steps, even when some keys miss. The
[deployment proof](../Proofs/HistogramBytes.lean) checks the 323-byte
module and shows that every published bin equals the number of
occurrences of its key. An admitted batch is too short to wrap a counter.

### Save counts larger than 255

A bin count can exceed one byte. `--write-u32le` saves every unsigned
word without narrowing. Here 300 zero keys produce a first bin of 300,
whose four bytes in hexadecimal are `2c 01 00 00`.

```sh
python3 -c 'import sys; sys.stdout.buffer.write(bytes(4*300))' > "$dir/keys"
"$l" trace "$hist" --wasm "$dir/hist.wasm" --u32le "$dir/keys" 3910 600 1 1
LORENZ="$l" node tools/plugin.mjs "$dir/hist.wasm" --u32le "$dir/keys" 3910 600 1 1 \
  --write-u32le "$dir/counts" --certify "$hist" --pages 1
od -An -tx1 -N4 "$dir/counts"
```

The Node host creates a new file. An existing destination refuses
the publication and consumes the call credit. `--write` continues
to accept only byte values. Both output modes keep the full payload
in the JSON receipt. A failed write can leave a partial file.

## Supply more than one reader

The [payout client](PluginPipelines.md#keep-policy-separate-from-the-batch)
reads one batch and a separate policy. The host can supply both as
lists or both as files.

For `run` and `trace`, supply arrays in signature order with `--reader CSV`
for each additional input. Use `-` for an empty array. With a scalar
limit each CSV may contain up to the larger of 4,096 words and that
limit. With a tuple, the CLI checks all words in the CSV before it
reports an over-capacity denial.
Use files when a list would exceed your shell's argument limit.

With files, choose `--bytes PATH` or `--u32le PATH` for the first input.
Each subsequent file can independently use `--reader-bytes PATH` or
`--reader-u32le PATH`. Keep CSV and file readers in separate requests.
A byte file supplies one unsigned word per byte. A u32le file supplies
one word per four bytes, least significant byte first. A partial word
is a file error. Admission and certification use word counts. The
host checks every file length and the grant before reading payloads.
Keep the files stable throughout a request. A size check cannot detect
every concurrent edit.
