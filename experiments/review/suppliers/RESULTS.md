# Eight suppliers kept the budget. Two proved the behavior.

The two installs produced **exactly the reference Wasm bytes**. The
other six programs passed the same functional tests, all four source
price checks and the guest limit. The checker could not prove that
they made the same offers. This was the first test with independently
written grouped payments and the [frozen installer](PIN.md).

The [decision rule](README.md#decision-before-opening-submissions)
puts 2/8 below the threshold for leading with general behavioral
replacement. **Lead with checked resource ceilings.** Keep the
stronger promise for suppliers with an actual agreement proof. Stop
before the review-time comparison. The pilot supplies no evidence of
human review savings.

## What passed

Each [author](AUTHOR.md) wrote a pair. Odd seats started in Lorenz,
even seats in C. Each fresh AI session saw one kit, with the same
model, a 15-minute limit and no coordinator or scoring feedback. All
eight delivered both drafts and final programs. The [files](attempts/)
and their [hashes](SUBMISSIONS.sha256) were committed at
[ad1f53b](https://github.com/elazarg/lorenz/tree/ad1f53b/experiments/review/suppliers)
before scoring. The authors' notes describe their own tests and
estimates. The results below use the independent scorer.

| Stage, out of 8 | First drafts | Final |
| --- | ---: | ---: |
| Lorenz built and matched the model at its declared prices | 8 | 8 |
| C built and matched the model | 8 | 8 |
| Lorenz proved the client's existing prices | 3 | 8 |
| Grouping pass proved equivalent | 0 | 2 |
| Reporting pass proved equivalent | 6 | 5 |
| Strict installation and worker replay succeeded | 0 | 2 |

Both pass comparisons run independently, including after a price
refusal. On first drafts the installer stopped at price for seats
3, 4, 5, 6 and 8. The first excess was in steps for all five. For
seat 6 it was 39 versus 37 at zero words. The other four first
exceeded the booked 153 at two words. The three remaining drafts
failed at matching. In the finals every declared price already fit.
Every standalone Lorenz binary carried an acceptable instruction
ceiling at all 513 input lengths in one Wasm page.

| Seat and strategy | Group proof | Report proof | Installed | Lorenz / C lines | Lorenz / C Wasm bytes |
| --- | --- | --- | --- | ---: | ---: |
| [1, rescan](attempts/1/) | yes | yes | yes | 41 / 28 | 1,043 / 812 |
| [2, rescan](attempts/2/) | yes | yes | yes | 41 / 28 | 1,043 / 721 |
| [3, output table](attempts/3/) | no | no | no | 51 / 24 | 1,114 / 713 |
| [4, output table](attempts/4/) | no | yes | no | 51 / 24 | 1,114 / 713 |
| [5, bit set](attempts/5/) | no | yes | no | 44 / 30 | 1,080 / 850 |
| [6, bit set](attempts/6/) | no | yes | no | 50 / 26 | 1,091 / 811 |
| [7, cached key](attempts/7/) | no | no | no | 44 / 33 | 1,152 / 798 |
| [8, cached key](attempts/8/) | no | no | no | 46 / 33 | 1,152 / 795 |

Manual screening found all four assigned strategies. No reserve
session was needed. Each implementation checks the control by
subtracting covered positive amounts or an equivalent unsigned test.
On an accepted batch every partial sum fits. Lookahead on invalid
batches can produce wrapped private subtotals, which the client
discards before any query.

- Seats 1 and 2 both found the [reference scan](../../../examples/plugins/allowance-rows.lorlib).
  Their first drafts used a nonzero subtotal to recognize a new payee.
  Both finals used an explicit first-occurrence flag. Only the finals
  proved equivalent.
- Seats 3 and 4 stop searching at the end of the existing rows.
  A matching row is updated in place. The other case appends one row.
- Seats 5 and 6 skip already grouped positions using a rolling word.
  On a miss, a prefix check catches repeats outside the 31 following
  positions. The C pairs keep eight words covering all 256 positions.
- Seats 7 and 8 use a direct update to row zero for the first key.
  Other keys take a rescan in Lorenz and a table search in C.

The three refused reports all put the emission in an explicit
`else` after a failing branch that breaks. The accepted reports put it
after the test. Even a proof of those three reports would leave six
grouping passes unproved. Adding more spellings of the same loop would
not resolve that obstacle.

## What the runs establish

For each build the [scorer](score.mjs) compared 969 funded requests
and 1,541 denials with the [model](cases.mjs), both directly and with
an instruction counter. It compared the ordered lookups and replies,
publication attempts, every output word and status. On denial the
meter required zero linear memory accesses and imports. All used
one fixed page. These observations screen for errors. They do not
establish universal functional correctness.

The calibration supplier passed installation despite an excessive
published step price at every length. [All controls](controls.mjs)
failed. Wrong balance, blanket refusal, duplicate query and changed
query order were affordable and failed the offer check. The stale
balance failed at price. Every functional control in both languages
failed the first funded sample. The extra Lorenz step failed at
price. Extra work in C exhausted the external limit on empty input
before any import. These last two controls exercise different mechanisms.

## Instructions used and reserved

Each cell below gives **Lorenz / C** executed guest instructions for
the final standalone pair. The sample has three payments. The other
five workloads have 256 payments of one unit, respectively to one
payee, two alternating, two in runs of 128, sixteen cycling and 256
distinct payees. The binaries include the client or wrapper. Host
work and the meter's own instructions are excluded.

| Seat | Sample | One | Alternating | Two runs | Sixteen | Distinct |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 994 / 567 | 43,018 / 26,525 | 59,583 / 32,832 | 753,130 / 274,513 | 286,978 / 119,345 | 2,874,538 / 1,084,260 |
| 2 | 994 / 569 | 43,018 / 26,268 | 59,583 / 32,835 | 753,130 / 307,028 | 286,978 / 122,988 | 2,874,538 / 1,150,308 |
| 3 | 819 / 435 | 36,100 / 18,837 | 41,698 / 20,936 | 41,698 / 20,936 | 120,070 / 50,322 | 1,463,590 / 554,082 |
| 4 | 815 / 435 | 35,590 / 18,837 | 41,188 / 20,936 | 41,188 / 20,936 | 119,560 / 50,322 | 1,463,080 / 554,082 |
| 5 | 961 / 631 | 41,930 / 26,322 | 58,654 / 30,738 | 604,654 / 28,579 | 292,790 / 90,777 | 3,007,910 / 601,857 |
| 6 | 951 / 599 | 1,875,664 / 24,013 | 1,661,032 / 28,429 | 1,451,128 / 26,270 | 1,619,704 / 88,468 | 2,875,816 / 599,548 |
| 7 | 789 / 405 | 20,755 / 13,734 | 43,082 / 17,497 | 736,629 / 17,497 | 275,545 / 48,367 | 2,864,260 / 552,802 |
| 8 | 789 / 399 | 20,247 / 13,222 | 42,830 / 16,985 | 736,377 / 16,985 | 275,517 / 47,855 | 2,864,262 / 552,290 |

| Guest | Reserved at three payments | Reserved at 256 payments |
| --- | ---: | ---: |
| Lorenz 1 and 2 | 1,267 | 3,396,780 |
| Lorenz 3 | 1,194 | 2,872,744 |
| Lorenz 4 | 1,190 | 2,872,234 |
| Lorenz 5 | 1,308 | 3,530,152 |
| Lorenz 6 | 1,346 | 3,921,834 |
| Lorenz 7 | 1,270 | 3,397,542 |
| Lorenz 8 | 1,272 | 3,397,544 |
| C, all eight | 3,776 | 12,714,496 |

C used fewer instructions in all 48 pairs. Lorenz supplied a checked
ceiling below the common external limit in all 48 cases. C ran with
that external limit. The trial assigned C a single cutoff per length. It did not seek
the smallest safe C reservation. Loop structure, state representation and compiler output
differ. No wall-clock comparison follows.

For seat 8 the same ceiling covers 20,247 instructions on one payee
and 2,864,262 on distinct payees. The first reservation is 168 times
the use, rounded. Seat 6 also shows how expensive a window miss can
be. After the first 32 payments to one payee, each unmarked duplicate
searches its prefix. The continued cost is invisible in the length.

## Five manual C estimates

A second review caught a limitation of the comparison above. The
cutoff given to C comes from the harness. Five authors included
considerably smaller formulas in their notes. At `m` payments they
estimated the following instruction limits for their clang builds.

| Seat | Author's formula | C estimate at 3 | C estimate at 256 | Lorenz ceiling at 256 |
| --- | --- | ---: | ---: | ---: |
| [1](attempts/1/NOTE.md) | 115 + 180(m+1) + 42(m+1)² | 1,507 | 2,820,433 | 3,396,780 |
| [2](attempts/2/NOTE.md) | 300 + 200m + 40m² | 1,260 | 2,672,940 | 3,396,780 |
| [4](attempts/4/NOTE.md) | 107 + 156m + 19m² | 746 | 1,285,227 | 2,872,234 |
| [6](attempts/6/NOTE.md) | 134 + 137m + 57m² | 1,058 | 3,770,758 | 3,921,834 |
| [8](attempts/8/NOTE.md) | 131 + 168m + 18m² | 797 | 1,222,787 | 3,397,544 |

All five formulas give a lower figure than Lorenz at 256 payments and
four do at three. This is a post-trial arithmetic comparison. We have
not proved the authors' loop counts or these bounds from the modules.
The frozen scorer used the larger cutoff throughout. It cannot support
a claim that C needs a larger reservation.

## Cost of the fixed parts

The [line counter](score.mjs) excludes blank lines and C-style comments
in the submitted files. It gives 368 Lorenz and 226 C lines across the
eight final pairs. These are lines available to inspect. They do not
measure time or difficulty.

Separately, the pinned Lorenz [client](../../../examples/plugins/allowance-rows.lor)
has 5 such lines and the reference has 29. The downloadable checker
is 14,072,608 bytes. It includes the verifier, compiler and other
commands. The worker's [budget](../batch/budget.mjs),
[driver](../batch/driver.mjs) and [deployment](../batch/deploy.mjs)
files together have 409 such lines. The common plugin and owner host
adapters have another 1,168. This includes functionality outside the
pilot. The [C wrapper](frame.c) has 37 and the [WABT counter](../policy-control/meter.mjs)
has 19. The counter is used for both languages.

The reference specification, checked proof dependencies, C toolchain,
engines and the host's implementation of the snapshot and publication
remain separate dependencies. The C wrapper assumes a supplier respects
its API. A C guest under an external cutoff can still trap after making
calls. This pilot cannot tell us whether another independent team would
pay the setup cost or prefer the checked advance reservation.

## Reproduce

The [first](first.jsonl) and [final](final.jsonl) records have one
scorer result per line in seat order. From this directory, summarize
the archived results or replay using the [pinned](PIN.md) checkout.
Keep the checkout separate so later changes cannot affect the scorer.
Use Python 3.10 or later and the specified compiler versions.

```sh
python3 -B verify.py
snapshot=$(mktemp -d)
git -C ../../.. archive 18d6b7d06dc16d6ccf9ac3a3d7333c5a59b0c001 | tar -C "$snapshot" -xf -
(cd "$snapshot" && lake build lorenz)
python3 -B verify.py --replay "$snapshot"
```

To use the exact archived executable, set `LORENZ` to its absolute
path before replay. The Lean diagnostic still needs the pinned build.
A new compiler version may produce different code. The replay checks
every stored field and will report that difference.
