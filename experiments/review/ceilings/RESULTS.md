# Can a host price ordinary Wasm?

**For these programs, yes.** Both frozen analyses bounded eight unchanged C
payment policies and two of four new C submissions. The first result was
inconclusive under the [decision rule](DESIGN.md#decision-before-testing).
The one permitted follow-up recovered both remaining entries, which
were the same binary. **The original threshold was missed.** Given the
payment results and this improvement on a known case, we chose to test
proofs on compiled Wasm directly. That was an engineering judgment.

These figures are **experimental**. After inspecting the programs, we
[proved separate deployment ceilings](../../compiler/ceilings/README.md)
for all ten distinct binaries. Those proofs check a balance at each
loop header. They leave the soundness of the two frozen methods and
their length tables open. The Lorenz checker still has more to say about
memory accesses, admission and when a plugin can offer a result.

## What we tested

The [rule](DESIGN.md) was committed at `4e59532` and the
[implementations and author kits](METHOD.md) at `0701a37`. The payment
comparison is **retrospective**. The coordinator had read the
[original results](../suppliers/RESULTS.md), author notes and source.
Four new AI sessions then wrote two [frame decoders](holdout/frame.md)
and two [warehouse validators](holdout/warehouse.md). Each had its own
kit and fifteen minutes. Separation was by instruction. We recorded
all [first drafts and final submissions](attempts/) at `738a3de`
before scoring the finals. All compiled unchanged and passed the models.

Entries 3 and 4 matched each other and the table program used during
development. Both warehouse submissions matched each other byte for
byte. The rule counts submitted seats. **Six distinct payment binaries
and three distinct fresh binaries differed from the development
controls.** No human authors or external hosts participated.

## Deployment ceilings

The unit is one attempted guest instruction inside `run`. The host
enforces a length limit. Other arguments, load values and import
results can vary. The maximum must cover every permitted length,
including incomplete records. Each column uses one method throughout.
“Seen” is the largest metered C count over in-range tests. Lorenz
prices are from the [paired implementations](../suppliers/PIN.md)
at `18d6b7d`. The new tasks have no author-paired Lorenz entries.

| C entry | Seen | Primary | Bit-vector | Single lengths | Paired Lorenz |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1 | 1,084,260 | 1,247,460 | 2,467,442 | 1,247,460 | 3,396,780 |
| 2 | 1,150,308 | 1,868,388 | 1,935,978 | 1,868,388 | 3,396,780 |
| 3 | 554,082 | 554,082 | 1,150,825 | 554,082 | 2,872,744 |
| 4 | 554,082 | 554,082 | 1,150,825 | 554,082 | 2,872,234 |
| 5 | 601,857 | 1,319,937 | 2,594,444 | 1,319,937 | 3,530,152 |
| 6 | 599,548 | 1,709,308 | 3,572,352 | 1,709,308 | 3,921,834 |
| 7 | 552,802 | 556,910 | 1,154,683 | 556,910 | 3,397,542 |
| 8 | 552,290 | 556,398 | 1,154,171 | 556,398 | 3,397,544 |
| Frame 1 | 126,990 | 180,199 | 217,177 | 180,199 | — |
| Frame 2 | 127,007 | 176,169 | 237,625 | 176,169 | — |
| Warehouse 1 | 5,934,947 | refused | refused | 5,934,947 | — |
| Warehouse 2 | 5,934,947 | refused | refused | 5,934,947 | — |

All 8 × 513 = 4,104 **length-specific** comparisons favored C, including
2,056 complete payment lengths. The smallest gap was 89 instructions
with the primary analysis and 28 with the independent one. There is no
general price ordering. Both frozen methods priced the C decoders
above [Lorenz's 135,215 and 127,023](../../../README.md). The
[later Lean proofs](../../compiler/ceilings/README.md#recheck-the-comparison-corpus)
brought the same two C binaries down to 126,990 and 127,020.
The better ceiling on each side differs by just 33 instructions.

A lower absolute ceiling can coexist with a larger gap to measured
work. On six of eight payment seats Lorenz's proved ceiling divided by
its largest observation was **smaller** than that ratio for the later
C proof. Compilers, implementations and proof precision all influence
the price. These counts do not measure execution time.

## The one change and what it cost

The [primary](primary.jsonl) and [independent](bitvector.jsonl) records
and the [follow-up plan](FOLLOWUP.md) were fixed at `8d5e93f`.
The primary analysis exhausted its work limit on a range spanning the
first complete triple. The bit-vector checker could not justify a
different loop over the holds. We ran the primary analysis separately
at every public length, giving it its usual work allowance **at each
length**. That removed uncertainty about the record count. We made
no further repairs to either method.

| Outcome | Primary | Bit-vector | [Single lengths](single.jsonl) |
| --- | ---: | ---: | ---: |
| Payment seats priced below the paired deployment ceiling | 8/8 | 8/8 | 8/8 |
| Fresh submissions priced | 2/4 | 2/4 | 4/4 |
| Distinct fresh binaries priced | 2/3 | 2/3 | 3/3 |
| All eight payments | 38.176 s | 117.997 s | 37.293 s |
| Frame 1 / 2 | 0.348 / 0.320 s | 1.275 / 1.366 s | 236.905 / 242.771 s |
| Warehouse 1 / 2 | 2.556 / 4.418 s | 0.721 / 0.974 s | 200.690 / 203.288 s |
| Total analysis time | 45.818 s | 122.333 s | 920.947 s |

The follow-up is expensive. Both frame deployment ceilings stayed
the same. The tables at smaller lengths changed. Payment tables were
identical. An initial follow-up exhausted temporary storage while
building both warehouses. We repeated all twelve entries with more
temporary space. The first ten tables and all other non-timing fields
matched. Times come from complete runs, exclude builds and replays
and depend on machine load. The improvement is on **one known binary**.
A fresh application is needed to test generalization.

## Replays and controls

Each method refused all ten [negative controls](controls.mjs), including
a guest that loops forever only at length seven. Both versions of the
primary method bounded 2,640 synthetic requests each. The independent
method bounded 1,584. Each also covered 6,156 executions of each
development program.

| Per submission | Funded | Denied in range | Additional oversized probes |
| --- | ---: | ---: | ---: |
| Payment | 969 | 1,538 | 3 |
| Frame | 9,521 | 12,290 | 3 |
| Warehouse | 11,749 | 28,810 | 3 |

We compared the original guest, a metered copy and the task model.
The payment driver includes its three oversized probes among 1,541
denials with a separate external limit. The fresh tasks run oversized
probes on the original bytes. A refused warehouse still ran with an
external test limit and received no price credit. No accepted case
exceeded its limit. Agreement on finite tests cannot rule out an unsound
analysis. The metric excludes host work, re-entry, data staging and
time. It does not establish successful return, correct payments,
memory confinement or safe publication.

## Reproduce

Here, `python3 -B verify.py` checks the frozen input manifests and
36 recorded summaries. For a complete repeat use [the pinned setup](METHOD.md#running-the-comparison)
with `LORENZ` set to the checker at `18d6b7d` and run

```sh
python3 -B verify.py --replay primary
python3 -B verify.py --replay bitvector
python3 -B verify.py --replay single
```

These commands rerun the controls and models, recompute every price,
check table hashes and compare every recorded field except elapsed
time. With an existing `TABLES=1` score file use
`python3 -B verify.py --tables PATH` instead.
