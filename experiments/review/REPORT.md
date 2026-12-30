# Which guarantees survive composition?

Results of the [review plan](PLAN.md) through the top-k admission study. The main design
change was to separate **the result a client promises** from the account
of **everything released while producing it**. The main change in deployment
was to admit inputs the compiler has never seen. A small binary for a
fixed example tells us little about the cost of the next request.

## One request after compilation

Compile a decoder once, provide new words, replace the decoder, and repeat
with the same client and admission policy. The [walkthrough](../../docs/Plugins.md)
includes the commands. Steps, cells, quota, guest instructions and host
CPU time are distinct measurements.

| Implementation | Wasm bytes | Guest operations on six words | Operation ceiling through 4,096 words | Control peak |
| --- | ---: | ---: | ---: | ---: |
| Original | 321 | 226 | 151,599 | 6 |
| Replacement | 321 | 234 | 143,407 | 5 |

These are reference builds. The [selection study](OPTIMIZE.md)
repeats the comparison after scalar optimization and extends it to an
independent policy input.

The replacement improves the ceiling while doing more work on this input.
At six words it could also pass the source gate at 53 steps. The client
fixes the threshold at 59 so a previous denial cannot become a host call.
The general replacement test alone promises neither identical payloads
nor identical denial. [The proof for these binaries](../../Proofs/Receive.lean)
covers both, for every input, allowance, credit and host reply. Only
initialized input and actually produced output are accessible in the
checked execution. A failed parse may still have written scratch.

[Node and the independent meter](../../tests/plugins.py) agreed on 1,857
requests per provider. [Talos and WABT](../compiler/talos/README.md)
also replay these open programs. The first 32 calls cover these
two decoders, including a refusal, an empty publication and a length above
the limit. Later cases exercise provider swaps, two private helpers,
counted loops, unequal input lengths and writes to earlier scratch words.
These checks test the correspondence of the model to actual WebAssembly. The host can perform a file write. The proof only
prices the guest and counts the attempt.

A second [client](../../examples/plugins/csv-column.lor) selects a CSV
column. It exercises raw input bytes, two scalar arguments, a helper,
and a result that can grow by one word. Python and Node agreed on 4,054
requests. One module handles files through 8,191 bytes on a single page.
A separate nested-scan test runs 100 by 100 visits without unrolling them.

A host-side regression showed up only with the larger inputs. Reading
an unchanged parameter traversed the trace of every earlier assignment.
At 8,191 bytes, [the replay](locals.py) used 7.71 CPU seconds before and
0.13 after keeping one value per slot, with the same 639,002 guest
operations. These are observations from one run. [The formal bound](../../Lorenz/Plugin/Locals.lean)
is on the number of retained bindings.

## What authorizes the next effect?

[Framed payout](../../examples/plugins/framed-payout.lor) receives a wire
image, a separate policy table and an expected total. A good frame supplies
a payment batch to a second provider. Only the final report can trigger a
callback. Both stages use ordinary loops over data arriving
after compilation. Neither has to trust a count supplied by the caller.

The [comparison](pipeline/README.md) checks 15,118 requests across nine
configurations. Joining two single-pass modules in host code made two
callbacks on success and one even when policy rejected the batch.
A single wrapper with private helpers reduced these to one and zero.
On the measured valid inputs it took two additional guest instructions
compared with host chaining. The intermediate is still in exported memory.

For wire `[7,10,8,5,7,3,0,1]`, policy `[7,20,8,5]` and total 18, a grant
of 2,064 steps, 28 cells and a frame admits all four builds. With both
original providers the report `[7,13,8,5]` takes 623
steps and 22 cells. The same reserved cells can be lent out again after
the call. The [external execution](../compiler/talos/README.md) shows why
target limits need a separate check on every swap.

| Decoder | Payout | Bytes | Guest operations on sample | Bound at (8,4) | Control depth |
| --- | --- | ---: | ---: | ---: | ---: |
| Original | Original | 845 | 1,343 | 3,842 | 7 |
| Original | Replacement | 853 | 1,136 | 3,838 | 8 |
| Replacement | Original | 845 | 1,369 | 3,826 | 7 |
| Replacement | Replacement | 853 | 1,162 | 3,822 | 8 |

[Lean](../../Proofs/FramedPayout.lean) checks the same source client with
all four pairs of providers. The proof relates the four exact binaries to
one mathematical decision on every representable input, allowance and
Boolean host reply. It requires initialized input prefixes only on
admission. It covers the ordered report, the first cap per payee, conservation
of the natural total, denial and the single credit spent on attempted
publication. A compatible price alone does not establish any of those
data properties. [An echo decoder](pipeline/RESERVATIONS.md) passes the
price check and changes the reported payments.

Adding a private encoder tests what the host can rely on after a buffer
has been reused. The [payout proof](../../Proofs/ReturnPayout.lean)
connects the actual offer to a framed encoding of the grouped payments.
A second [proof](../../Proofs/FramedHistogram.lean) recovers every
natural count by decoding the offered frame. Both check the deployed
bytes under ordinary execution and with each pass restricted to its own
initialized regions. A host refusal changes the status and still spends
the credit. A malformed frame never reaches the second pass.

Three decisions follow from exercising the boundary.

* **Keep admission up front.** Pricing the consumer at the producer's
  declared width is conservative. With steps alone constrained, a perfect
  prediction of the actual length recovered 44 of 96 valid payout requests.
  With steps and cells constrained together, it recovered five. Testing
  after the first pass recovered the same five and left 32 paid shortfalls.
  [The alternatives](pipeline/RESERVATIONS.md) are simulations. The cases
  are deliberately varied stress tests, with no traffic frequencies assumed.
* **Make acceptance a client decision.** A library gather returns its
  miss count. A framer returns its input length. Treating both words as
  permissions suppresses all complete selections and can authorize partial
  ones. The [new client](../../examples/plugins/gather-frame.lor) tests
  the first count for zero and accepts every framed result, at six extra
  steps and no extra scratch. The [proof](../../Proofs/GatherFrame.lean)
  covers empty selections, repeated indexes, missing entries and the
  length limit needed to exclude counter wraparound.
* **Retain the prices the host checked.** A [queue](../../tests/plugin_quote.mjs)
  can reserve source steps, guest instructions and call credits from one
  immutable quote. Two invalid inputs can have identical replies and
  different costs. A source denial spends no steps, yet its guest executes
  the gate. The [three denial bounds](../../Lorenz/Plugin/Denial.lean)
  depend on which resource runs short first.

## How long does a private result cost space?

A pass needs the preceding output while acquiring its destination.
After that read it can [return the old buffer](../../Lorenz/Plugin/Pipeline/Usage.lean).
The [composition proof](../../Lorenz/Plugin/Pipeline/Scratch.lean) uses
the same borrow and return operations as an ordinary procedure. A suffix
needs two numbers, its first width and the greatest simultaneous width.
Prepending a pass of width `w` creates one new overlap, `w + first`.
The external readers stay borrowed throughout the invocation.

These requests compare the sum of all widths at `53217bc` to the
greatest adjacent pair. Both add the same external reader lengths.
Guest instructions count successful execution through the host call.

| Request | Cells before | Cells after | Guest ops before | Guest ops after |
| --- | ---: | ---: | ---: | ---: |
| Return payout on 8 and 4 words | 46 | 38 | 1,514 | 1,512 |
| Histogram of 2,000 escaped zeros | 20,012 | 16,010 | 302,189 | 302,187 |
| 64 copies of two words, baseline | 130 | 6 | 4,822 | 4,698 |
| Five independent widths 1, 8, 3, 1, 7 | 40 | 31 | 697 | 723 |

The one-page histogram now fits a grant of 16,384 cells. It still denies
at 16,009 cells before its first load. The last row shows the cost of
finding a maximum at run time. Its largest adjacent sum is 11 while
the two fixed buffers reserve 8 and 7 words. No adjacent pair needs
all 15. Where the [price compiler](../../Lorenz/Plugin/Pipeline/Price.lean)
can prove a later pair dominates an earlier one, it omits the comparison.
The [route tests](../../tests/plugin_routes.py) move the peak between
passes in a single binary, including empty and tied buffers.

One and two passes keep their previous gates. Longer programs should
be recompiled and certified again. An old module can deny a newly
affordable request.

## What should the checker know about data?

Three comparisons changed the design. Each holds the task fixed and
varies what the language or the compiler can express.

* **Pair only the work which is actually paired.** An interleaver can
  process no more pairs than the shorter input. The same [provider](../../examples/plugins/interleave.lorlib)
  qualifies at 24,583 steps and 12,289 cells under a common length and
  at 13 steps and 4,099 cells under a paired price for lengths 1 and
  4,096. The output bound becomes constant with one length fixed.
  Both inputs still occupy space in full. The [tighter gate](../traversal/README.md)
  costs 25 more bytes and ten more guest operations on this request.
* **Keep alternative loop shapes.** For [four words](../compiler/talos/README.md#counted-loops),
  a countdown reduced the unpacker's bound from 959 to 774 guest operations
  while removing 12 bytes. Unrolling the varint encoder reduced its bound
  from 657 to 549 and added 135 bytes. Keep both candidates until the
  deployment caps and objective are known. [Unpack](../../Proofs/UnpackBytes.lean)
  connects the selected bytes to the decoded words for all admitted inputs.
* **Allow an update where the checker already knows the owner.** A
  [histogram](../histogram/README.md) with one bin per input position
  can meet a million guest instructions through 222 keys by rescanning.
  Requiring that limit at 4,096 keys ruled this approach out. Updating
  only the pending part of the current output cut the ceiling from
  335,695,921 to 245,813 at the same 8,192 cells. On 64 keys this doubled
  stores but eliminated 3,968 loads. No operation reaches the input,
  earlier committed output or unwritten capacity through the update.
  The [proof](../../Proofs/HistogramBytes.lean) includes dirty scratch,
  out-of-range keys and the bound that rules out counter overflow.
  The [interpreter comparison](../histogram/replay.py) checks first
  and last bins separately because a reversed list favored the last bin.

The histogram needed no pointer type and no public read access to scratch.
The [codec](../../lib/codec.lorlib) also runs unchanged when its input
must survive the call. Each original word is touched once per pass.
The [adapter](../../Lorenz/Loan/Adapter.lean) retains the function's
published price and adds two steps per output word. Early exit would
leave the rest of the input in place, so this translation checks for
a complete forward visit. [The byte proof](../../Proofs/DeltaBytes.lean)
covers the composition at a cost of `20*n + 12` steps and `3*n` cells.

A harder application challenged the need for a general heap compiler.
Select 512 out of 4,096 readings in four million steps, 5,120 cells
and a single page. Two ordinary streams [met the target](../topk/README.md).
The [application](../../examples/plugins/topk.lor) takes only real samples,
including zeros and duplicates. The mathematical specification takes
a prefix of a [descending merge sort](../../Proofs/TopKSpec.lean).
Direct rescanning with a separate reader of eight slots is still cheaper
for a small selection.

The 790-byte build in `2ba6c7e` demonstrated a different loss. The
consumer can see at most 512 candidates, yet the original deployment
price allowed it to order 4,096. Keeping the two extents separate
reduced the whole-module ceiling from 422,414,509 to 9,383,597
instructions with identical bytes. The [general proof](../../Lorenz/Plugin/Pipeline/Ceiling.lean)
preserves all previously sufficient instruction caps.

At four readings, selecting three still reserved 2,895,404 source
steps and 1,028 cells for a path measured at 1,638 steps and ten cells.
Proving a [second width bound](../../Lorenz/Stream/BySize.lean)
from the repeat count brings the reservation down to 3,868 steps
and 12 cells. The price determines whether the host sees a call.
The [control](../topk/README.md#pricing-only-real-samples) pins the
old budget and recovers the old bytes. A full-size request pays 16
more guest instructions to compute the new gate.

## Which width should the next helper use?

The source gate charges a portable width. For a submitted module the
checker also knows the body that produced the intermediate array.
[Use the smaller bound](../../Lorenz/Plugin/Pipeline/Bound.lean)
to price the next guest call. The retained output cannot exceed
either bound, including after a partial write is discarded.

With a zero table of length 4,096 and one index, the [lookup](../../examples/plugins/gather-frame.lor)
scans just the index and reads one table element. The formatter receives
at most one result. Adding a histogram before the formatter tests
propagation through both handoffs. Relative to `68334ae` the deployed
bytes, source gate and deployment ceiling are identical.

| Request | Prior guest ceiling | Refined ceiling | Executed |
| --- | ---: | ---: | ---: |
| Gather and frame | 155,827 | 217 | 217 |
| Gather, count and frame | 401,628 | 318 | 309 |
| Gather and frame, lengths reversed | 290,962 | 290,962 | 290,962 |
| Gather, count and frame, lengths reversed | 536,763 | 536,763 | 536,754 |

The [controls](../../tests/plugin_accept.py) check both length orders,
one operation short and an out-of-range index. Taking the shorter of the
reader lengths would underprice both reversed requests. Using the
published maximum alone obscured what the linked binary could do.

## Is a compatible replacement interchangeable?

Take the [delta round trip](../../examples/plugins/delta-roundtrip.lor)
and change the decoder's state update to `set previous = previous;`.
The provider still exports the same four operations and passes the
price and relinking checks. With `[1,8,4]` and both initial samples
set to 2, the original sends `[1,8,4]` and the replacement sends
`[1,9,4294967294]`. Both calls cost 72 steps, nine cells and one credit.

Replay all arrays of length zero through four over `{0,1,8,4294967295}`,
with a common initial sample from that set. The [test](../../tests/plugin_same.py)
finds zero differences among the 20 shortest calls and 1,296 among
the other 1,344. It also checks a positive control with renamed slots
and the two additions reversed. The compiled bytes differ, and all
1,364 responses match.

The [optional check](../../docs/PluginReplacement.md#require-identical-behavior-on-every-input)
proves the positive control for all inputs, even with unequal seeds,
and refuses to certify the stale state. It compares the next state as
well as the emitted word. Clients can still buy a cheaper gate or
deliberately change a policy with ordinary replacement. Each accepted
build needs its own target certificate.

The [same comparison](../../Lorenz/Stream/Correspondence.lean)
also proves the two frame decoders agree for every input. Each
visit changes the phase and either emits a word or stays silent.
A saved zero and an absent word need different representations.
Changing each of the initial phase, presence, value, next phase
and final acceptance in isolation defeated the proof. It still
succeeds inside [framed payout](../../examples/plugins/framed-payout.lor),
where the second stage is unchanged.

One failed comparison exposed an interaction between optimization
and proof search. Initially the decoder's emitted value was provably
equal *before* simplification. After case analysis on the simplified
form, a conditional with two zero arms remained. Dropping equal arms
after each split restored the proof. It also made the old depth test
vacuous. The [new test](../../tests/Algebra.lean) needs the fact
`x < k` to prove `x % k = x` on each arm. The 15-split control passes
and 16 splits exhaust the configured depth.

## Can archived clients still buy the same work?

The [plugin study](../../trials/05-plugins/RESULTS.md) saved each
author's source and a quote at 100 words. The [offline replay](replay_plugins.py)
reads the last passing reply in each session. It calculates the grants
from the saved client formulas, checks the quote at every tested length
and compares the 100-word quote with the archive. Swaps use the original
client unchanged.

With the Linux x86-64 checker at `eea7f04` all 42 builds and all 42
replacements passed both seeded sets. Node executed 132,714 requests
on the examples the scorer could show an author and 132,330 on the
held-out examples. These include denials one step or cell below the
price and runs without a call credit. The nine original designs also
passed their 143 author-supplied examples. The trial saved no binaries
or full input traces. The replay recompiles the sources and regenerates
the inputs. It involves no new author sessions.

## Does bulk append need a new growth contract?

A copy stream already publishes `width len(src)`. When the caller
knows the input length, it can price the reservation at that bound.
In these [tests](../../tests/request_price.py), the destination
contains 17 and the source contains 7 and 42. A procedure that allows
up to 4,096 new words used to quote 4,134 steps and 8,200 cells.
It now quotes 40 and 12, the same as a limit of two.

| Available cells | Outcome | Steps | Cell peak | Publication |
| --- | --- | ---: | ---: | --- |
| 0–5 | Too little to start | | | |
| 6–8 | Storage refusal | 30 | 6 | `[17]` |
| 9 and up | Append | 40 | 9 | `[17,7,42]` |

Reducing the literal would be wrong. Add 99 to the source and supply
12 cells. The wide implementation publishes `[17,7,42,99]`. The
two-word variant publishes `[17]` and skips the allocation entirely.
Even cancellation matters. A destination of length one can retain a
capacity of three after cancelling a two-word reservation.

[The pricing rule](../../Lorenz/LocalPrice.lean) requires equal results
and equal resource use for **every** available cell count. It changes
only the analysis. The [stream calculation](../../Lorenz/Borrow.lean)
also charges both passes by reader. Looking up two keys in a seven-word
table dropped from 4,321 steps and 8,218 cells to 107 steps and 30 cells.

The procedure's portable quote remains 36,912 steps and 12,300 cells.
It covers other bodies that satisfy the procedure contract, including
one that chooses to grow by the full 4,096. This is where a separate
bounded-input guarantee would still help. On the 44 current example
pools, seven linked quotes fell and all portable ones stayed unchanged.

## Client evidence

The same 28 named pools and imports from `68d08a0` went through both
checkers. Each row asks a different question.

| Question | Baseline | Reviewed |
| --- | ---: | ---: |
| Selected code meets its declared header | 28/28 | 28/28 |
| Static linked estimate fits the repeated numeric limits | 12/28 | 13/28 |
| Portable admission at the header limits | 12/28 | 12/28 |
| Portable admission and every header observation | 6/28 | 6/28 |
| Spending at the portable estimate | 11/13 | 11/13 |
| Exact release list at that estimate | 1/21 | 1/21 |
| Same arrays as a final sequence of whole releases | 5/21 | 7/21 |

`portable --header` agrees with restating the obligations on all 28.
Changing one expected empty array to `[17]` leaves the admission result
unchanged. Both linked and strict portable checks reject that claim.
A matching suffix is also weak evidence for authorship. A provider that
privately released `[17]` made a suffix test pass even when the client's
first actual result was `[99]`.

For 64 distinct results the [publication experiment](publication.py)
measured a peak of two linked cells and a portable estimate of five.
Holding all results to the end took 128 and 257. Immediate ordinary
releases used as little memory as publication but established only
the last result across replacements. Keep the audit trace, and let the
client mark results with `publish` as soon as they are ready.
The original 21 exact release requests above were left unchanged.

## Which abstractions paid for themselves?

* **Conservation.** The [account proof](../../Lorenz/Accounts.lean) already
  rules out making credit. Feeding this fact back into the [call transfer](../../Lorenz/QuotaFacts.lean)
  tightened a three-call example from `0..7` to `1..7` at 59 steps,
  13 cells and one frame. The [controls](../../tests/quotas.py) realize
  both endpoints. Per-output bounds can still lose a joint bound after
  splitting and rejoining balances.
* **What the caller buys.** A payment, a returned owner and the next
  affordable operation have to describe the same exit.
  [Worker receipts](../../docs/Purchase.md) keep this correlation.
  The [allocation experiment](ECONOMY.md) found cases where no single
  system of unit prices selects the best feasible schedule. Keep the
  scheduling objective outside the core.
* **Growth.** Report the order of the published formula. Claim tight
  execution costs only with additional evidence such as the
  [search proof](../../Proofs/SearchPrice.lean). Fixing a reader can
  change the answer. The [one-row edit distance](distance.py) matched
  320 independent calculations, including the final row. Keep the exact
  finite allowance for admission.
* **Optimization.** Reusing a slot did nothing on 16 ordinary word
  examples in the first experiment. At 128 repeated squarings it cut
  128 locals to one. With live inputs it cut 130 to three. The [probe](reuse.py)
  also checks changed code. Later removal of inert work improved two
  ordinary examples. For `score` the change was 122 to 80 operations,
  394 to 173 bytes and 19 to nine locals.
* **Native resources.** A proposed schedule can reduce registers without
  improving residency after rounding. In the [native study](NATIVE.md),
  ten to six registers did cross a threshold. The synthetic profile fit
  four groups instead of two. No device timing follows. The
  [timing model](../../Lorenz/Timing.lean) allows an explicit distance
  and service time when available. Array length alone cannot supply them.

## Reproduce the comparison

Use a saved checker from each revision for historical comparisons. For
the scope test freeze the imports as well as the clients because a newer
provider can use syntax the baseline did not understand.

```sh
lake build
lake env lean tests/Audit.lean
lake test
python3 -B tests/wasm.py --all
review=experiments/review
fixed=$(mktemp -d)
git archive 68d08a0 examples lib | tar -x -C "$fixed"
python3 -B "$review/scope.py" --corpus "$fixed" --details
python3 -B "$review/publication.py"
python3 -B "$review/replay_plugins.py"
python3 -B "$review/locals.py"
python3 -B "$review/reuse.py"
python3 -B "$review/distance.py"
python3 -B "$review/economy.py"
python3 -B "$review/pipeline/check.py"
python3 -B "$review/pipeline/reservations.py"
python3 -B experiments/histogram/compare.py
python3 -B experiments/histogram/replay.py
python3 -B experiments/topk/study.py
python3 -B experiments/topk/bounds.py
python3 -B tests/plugin_same.py
python3 -B tests/request_price.py
```

Pass `--baseline-only --lorenz PATH` to `scope.py` and `publication.py`
for `68d08a0`. Use `--previous PATH` with `locals.py` for `1470000`
and `reuse.py` for `9a71252`. The native and external replay studies have
their own setup instructions. The [author trials](../../trials/04-difficulty/RESULTS.md)
are separate evidence. Passing a compiler test says nothing about a
person's ability to write the program.
