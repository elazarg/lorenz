# Can the worker install a payment policy it has never seen?

The [calibration supplier](../batch/supplier.lorlib) uses the reference
algorithm. The [warehouse test](../../../docs/Fit.md) used programs
available during development. This pilot asks whether independent
implementations can pass the same checks. The author sessions are AI
sessions. They cannot measure human review time or demand for this service.

## Decision before opening submissions

Keep the [client](../../../examples/plugins/allowance-rows.lor), its
[reference](../../../examples/plugins/allowance-rows.lorlib), the
[installer](../batch/budget.mjs), the checker release, authors' materials
and scorer fixed. An installed supplier must pass all of these tests.

1. Its unchanged library builds alone under the client's source interface.
   Match the model at the supplier's declared grant, including denials
   one unit short on every positive source axis.
2. The actual replacement succeeds with `--fit --same`, without a custom
   proof, special case or supplier hash. The host builds a proposed
   binary using the same options for every supplier and installs that
   binary with `installSupplier`. Compare the 513 installed prices with
   the client's steps, cells, frames and credit schedule.
3. Use one Wasm page. At `m` complete payments every installed guest
   operation ceiling fits `192*m*m + 512*m + 512`, at most 12,714,496.
   Replay at the certified per-length guest ceiling and check the full
   worker's delivery on a three-payment message. No denial may touch
   linear memory or import a call. No execution may hit a fuel cutoff.
4. All the [bad controls](controls.mjs) fail. A price refusal counts as a
   refusal, and we record its cause separately from a failed offer proof.
   Any incorrect installation stops the experiment for investigation.

Score the first two independently correct Lorenz implementations of
each of four strategies, in seat order. Correct here requires a build,
matching standalone replays and manual inspection of the algorithm and
contract. It remains a screening judgment. An installation refusal or
unproved price never permits replacing a correct entrant. Publish every
attempt even if the screen fails. If eight correct implementations do
not cover four distinct strategies after the reserve seats, report an
inconclusive pilot and the stage counts.

- Six or more of eight installations, with every bad control refused,
  warrant an independent review-effort comparison.
- Four or five are inconclusive. Separate proof failures from true
  resource differences before another trial.
- Fewer than four mean the present installer is too narrow to lead
  with general behavioral replacement. Lead with checked resource
  ceilings and limit replacement claims to the cases established.

## Authors and controls

Use eight fresh sessions of the same model, with no project history.
Give each only its [brief](AUTHOR.md), one [kit](kit.py) and up to
15 minutes. Use instruction-based separation. Sessions have no
permission to access other checkouts, the network, the scorer, one
another or the reference body. Keep first drafts before compiler
feedback. Allow self-directed revisions. No feedback from the scorer
or the coordinator. Freeze both submissions before running the scorer.

| Seats | Assigned strategy | Reserve |
| --- | --- | --- |
| 1, 2 | Rescan the input for each payment | 9 |
| 3, 4 | Search and update the output table | 10 |
| 5, 6 | Mark grouped input positions in a bit set | 11 |
| 7, 8 | Cache the first one or two distinct keys, use a general method for others | 12 |

Odd primary seats start with Lorenz, even primary seats with C.
Use at most one reserve seat per strategy, only if a primary seat's
Lorenz submission is missing, fails the correctness screen or uses
another strategy. Review actual algorithms. A spelling change, renamed
flag or reordered test does not establish algorithmic diversity. Count
a cache only when at least one key bypasses the general scan or search.
A bit set must actually avoid redoing a group.

Each author writes a pair. The C [wrapper](frame.c) fixes the same
length, source admission and import order obligations. C supplies two
ordinary functions. The wrapper does not prove that a supplier obeys
the API. Inspect sources before compiling. Both programs use the same
workloads and receive the same external limit. Lorenz must additionally
prove its guest ceiling. C runs under the external limit directly.
An observed C run under its cutoff gives no all-input bound.

Record build and test results, executable sizes, number of changed
source lines requiring review, outcome of both pass comparisons, first
stage of failure and used versus reserved instructions on six workloads.
The fixed client, verifier and C wrapper are one-time trust costs. Show
their sizes separately. Count nonempty, non-comment lines in each
submitted file as the source available to inspect. Do not equate lines
with time. If the installation threshold passes, use fresh reviewers
with the same time limit and record actual elapsed time and lines
inspected, evidence used and false decisions for C and Lorenz. Include
the bad controls in that review. If the threshold fails, no review
savings claim is possible and we stop before that comparison.

## What the scorer checks

[The request set](cases.mjs) contains 969 funded calls. It includes
unsigned limits, repeated and nonadjacent keys, incomplete records,
control overflow, late invalid amounts, missing and interrupted lookups,
credit exhaustion, refusal and interrupted publication. A JavaScript Map
and exact sums produce the oracle. Reuse each instance through the suite.
Invoke each module a second way with a [WABT counter](../policy-control/meter.mjs)
on every executed instruction excluding delimiters and instrumentation.
Compare status, the complete ordered query and reply log, attempted
publication and all payload words. Each attempted import spends one
credit. These observations determine spent and remaining credits.

For each of the 513 lengths, withhold one unit of each positive request
threshold in turn, leaving the other grants intact. Add three excessive
lengths. The [replay](replay.mjs) checks both original and instrumented
guests. On denial, supply no payload and require zero loads, stores and
imports. These are samples of contents, grants and schedules, even when
all lengths are represented.

[Offer diagnostics](Offers.lean) run each pass comparison separately
at the submitted declaration, even after an installation price refusal.
Success on those checks alone cannot authorize installation. A missing
proof does not establish different behavior. C and Lorenz calibration
are included so failures in the harness are visible too.

## Run from a built checkout

Use the pinned checker and sources together with Node, clang with
wasm32 support, wasm-ld, WABT and the repository Lean toolchain.
From this directory, run the following.

```sh
sha256sum -c TASK.sha256
node controls.mjs
```

Use `python3 -B kit.py "$release" work 1` to reproduce the
first author's starting files. The directory `work` must be new. The
kit copies four guides, omitting the section that discloses the
reference strategy. To score a submission after reviewing both files,
run `node score.mjs work`. Supply `work/first` to score a first draft.
The scorer copies source files to temporary directories. It never
edits a submission or the original client.
