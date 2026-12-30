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
a deployment ceiling of 422,414,502. The [compiler](../../Lorenz/Plugin/Chain/Certificate.lean)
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
