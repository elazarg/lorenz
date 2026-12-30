# Can ordinary streams meet a top-k budget?

Yes. For 512 results from 4,096 unsigned 32-bit samples, require at most
4,000,000 source steps, 5,120 cells, one Wasm page and strictly fewer than
79,712,833 guest instructions at those lengths. The last figure comes from
the original position-based rescan. [Two ordinary streams](topk.lor)
meet all four limits. This workload alone gives no reason to add a loan
entry point.

**This experiment pads with zeros.** Its result always has exactly `k`
words, like a heap initialized with `k` zeroes. For input `[8,2]` and
`k=4` it publishes `[8,2,0,0]`. The [application](../../examples/plugins/topk.lor)
publishes only the two actual samples.

## Reproduce

Run from the repository root with the built CLI, Python 3.9+ and Node.

```sh
python3 -B experiments/topk/study.py
l=.lake/build/bin/lorenz
p=experiments/topk/topk.lor
"$l" target "$p" --lengths 4096 --pages 1 --ops 10000000
"$l" trace "$p" 8,2,8,4,12,3,1,8 2896360 1032 1 1 4
```

The trace sends `[12,8,8,8]`. Set `LORENZ` to select another executable
for [the study](study.py). It compiles once per program, obtains quotes
by certifying those bytes and calls [Node](engine.mjs) repeatedly on each
instance. Python sorts the input with zero padding independently and
checks the attempted payload, status and debit. Source traces with
`--wasm` use the same binaries and little-endian word files.

The run covers 3,068 engine cases and 137 traces. It enumerates every
array of length 0 through 4 over zero, one and the maximum word for
`k=0..5`. Larger cases include duplicate cutoffs, all equal values, both
input orders and seeded random words. For scalar requests it also tests
missing or malformed arguments, denial, validation, exhausted credits
and refusal. These finite comparisons test the result algorithm.

## Checked ceilings at 4,096 samples

| Program | k | Source steps | Cells | Guest instructions | Bytes |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Position rescan](rank.lor) | 512 | 52,435,979 | 5,120 | 79,712,833 | 374 |
| [Count rescan](rescan.lor) | 512 | 23,076,875 | 5,120 | 52,450,881 | 375 |
| [Direct scalar request](direct.lor) | 512 | 23,077,397 | 4,608 | 52,448,320 | 370 |
| [Select then order](topk.lor) | 512 | 3,877,480 | 5,120 | 9,383,590 | 778 |
| Count rescan | 8 | 360,587 | 4,112 | 819,609 | 375 |

All use one page, one source frame and at most one publication. The
two-stage program needs two guest frames. Its 9,383,590 instruction
ceiling now covers every request. Before `db3032f` the same bytes had
a deployment ceiling of 422,414,502. The [compiler](../../Lorenz/Plugin/Pipeline/Ceiling.lean)
now retains the 512-word limit on the intermediate reader even when
the memory stride is 4,096.
One seeded full-size trace used 3,575,359 source steps and 9,163,119
guest instructions. Host work and elapsed time are outside these bounds.

The first two programs take a slot reader of length `k` followed by the
samples. The slot values are ignored. Smaller requests can reserve less.
The other two take just the samples and a word `k`. Admission uses lengths
and reserves for 512 results even when `k=0`. A funded zero request
publishes an empty list with one credit. Values above 512 fail validation
without a debit. All sample words are valid, including `0xffffffff`.
Insufficient funds or a reader longer than 4,096 words cause denial first.

## Why selection helps

For positive `k`, try each bit from high to low. Keep it if at least
`k` samples reach the proposed threshold. This test is monotone, so the
32 scans find the greatest feasible positive threshold or zero.
Fewer than `k` values strictly exceed it. Start with `k` copies of the
threshold and overwrite a prefix with those larger values, including
duplicates. This gives the desired multiset even when the input is short.

The ordering stage rescans only these candidates. Each scan counts copies
of the current inclusive cap and finds the greatest smaller value. After
all copies are consumed, that smaller value becomes the new cap. The
[direct control](direct.lor) uses the same interface and ordering rule
on the full input. It saves 512 cells but exceeds the source step limit.

For comparison, `growth lib/heap.lorlib largest --fixed dst 512 --at 4096`
reports a public loan ceiling of 3,620,867 steps and an expanded ceiling
of 1,763,331. These cover the [loan](../../lib/heap.lorlib) alone. A host
entry would also need to initialize scratch, dispatch and publish.
The study measures no open guest cost for that hypothetical bridge.

## Pricing only real samples

The [application](../../examples/plugins/topk.lor) never selects more
samples than it receives. The [width proof](../../Lorenz/Stream/BySize.lean)
lets the first stage publish this fact. Admission uses `m = min(n,512)`
for the length of the second input. This distinction would be wrong
for the zero-padded experiment above.

```sh
python3 -B experiments/topk/bounds.py
```

The control pins the former first-stage budget. With `--previous PATH`
pointing at the CLI from `2ba6c7e` the script also checks byte equality
between the pinned control today and the original unpinned client then.

| Readings | Pinned steps | Inferred steps | Pinned cells | Inferred cells | Pinned guest limit | Inferred guest limit |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 2,894,444 | 2,668 | 1,024 | 0 | 6,586,029 | 10,419 |
| 4 | 2,895,404 | 3,868 | 1,028 | 12 | 6,588,761 | 13,723 |
| 8 | 2,896,364 | 5,420 | 1,032 | 24 | 6,591,493 | 17,827 |
| 256 | 2,955,884 | 789,100 | 1,280 | 768 | 6,760,877 | 1,834,675 |
| 512 | 3,017,324 | 3,017,324 | 1,536 | 1,536 | 6,935,725 | 6,935,731 |
| 4,096 | 3,877,484 | 3,877,484 | 5,120 | 5,120 | 9,383,597 | 9,383,603 |

The new gate adds 14 bytes to the 790-byte binary and six guest
instructions on the funded four-word example. Both builds select
`[4294967295,2,2]` from `[0,4294967295,2,2]` with `k=3` using 1,638
source steps and ten cells. At 3,868 steps and 12 cells the pinned
client denies the request and keeps its call credit. The inferred gate
admits it and makes one call.

[Theorems `covered` and `cells`](../../Proofs/TopK.lean) give the
one-way admission guarantee for the old **source** grant and exact
peak usage on any funded input. An invalid count holds only the reader.
Otherwise the peak is `n + 2*min(n,k)`. Deployment limits for guest
operations and bytes need a new check. Both builds use one page.

## Pricing a requested count

The [counted client](../../examples/plugins/topk-count.lor) imports the
same [two stages](../../lib/topk.lorlib). Its sole change is
`width <= arg(0)` immediately before `then`. This requires the selector to
prove that its peak scratch fits the requested count, even on failure.
Use `m = min(n,512,k)` instead of `min(n,512)`. The first pass still costs
at most `240n + 2655` steps. The second pass reads at most `m` words,
which matters because its work grows quadratically.

The [same script](bounds.py) compares 36 combinations of lengths and
counts, including a count above the limit and the largest unsigned word.
For 4,096 readings the original length-only grant stays at 3,877,484
steps, 5,120 cells and 9,383,603 guest instructions. Both modules fit
one page. The added gate increases the file from 804 to 828 bytes.

| Requested | Steps | Cells | Guest limit |
| ---: | ---: | ---: | ---: |
| 0 | 985,708 | 4,096 | 2,807,995 |
| 1 | 985,735 | 4,098 | 2,808,063 |
| 8 | 986,540 | 4,112 | 2,809,939 |
| 64 | 1,031,788 | 4,224 | 2,913,147 |
| 511 | 3,866,215 | 5,118 | 9,357,993 |
| 512 | 3,877,484 | 5,120 | 9,383,611 |

The script generates a permutation after both compilations and
substitutes the unsigned maximum and a tied second place. At the
eight-result grant the original denies before staging and spends
no credit. The counted module makes one offer, matches the reference
sort and uses 939,435 steps, 4,112 cells and 2,698,564 guest instructions.

At 512 results the counted gate costs eight more guest instructions in
the ceiling. If the count is unavailable or usually at capacity, the
length-only client may fit a smaller deployment budget. A host using
the cheaper eight-result quote must check the count before staging inputs.
The [compiled proof](../../Proofs/CountTopK.lean) covers the exact offer
and establishes agreement with the original client precisely when the
admission decisions agree. [The host checks](../../tests/plugin_handoff.py)
cover changed arguments, a short grant and a replacement that uses the
wrong word.
