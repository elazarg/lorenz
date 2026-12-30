# Do the instruction ceilings require a new source language?

Five [hand estimates](../suppliers/RESULTS.md#five-manual-c-estimates)
for compiled C are below the paired Lorenz ceilings at 256 payments.
Can a small checker recover competitive ceilings from the Wasm bytes
without changing the C? A host can already stage lookups privately,
spend fuel and commit a report after return. An advance bound would
give it a stronger basis for deciding whether it can finish the guest
work it starts.

## Scope

Count the instructions executed by one invocation of the exported
`run` function. Include block and loop entries and attempts to call an
import. Resuming at a loop head after a backward branch does not pay
for its opener again. Delimiters and work in the host are free. This
is the [existing metric](../policy-control/meter.mjs). Count even the
path up to a trap or interrupted callback.

The first i32 is a public word length `n`. The caller enforces
`0 ≤ n ≤ N`. Other arguments, input contents, loads, mutable globals
and import results can be arbitrary. A successful analysis supplies
a ceiling for each length. It may give one safe ceiling to several
lengths. The deployment ceiling is the maximum over `0..N`.
If the checker uses a proposed loop bound, it must check it against
the instructions. No source assumptions, manual trip counts,
supplier hashes or trusted hints.

This checks **guest instruction counts only**. A finite bound does
not prove successful return, memory confinement, correct publication,
admission before reading the payload or freedom from traps. A call
back into the guest starts a separate invocation. The host must charge
or prevent it. A prototype may rely on an external Wasm validator and
an arithmetic solver. Record those assumptions separately from any
Lean proof. Replays check a proposed analysis.

## Separation

Develop on [the C policy](../policy-control/policy.c) and [the table
control](../suppliers/control.c) using their existing build settings.
Use small synthetic loops to test the checker. Freeze the implementation,
compiler flags, scoring code and author materials before looking at
the checker's output for any other implementation.

- Rebuild the [eight C submissions](../suppliers/attempts/) unchanged
  using [the original wrapper and compiler flags](../suppliers/c.mjs),
  with `N = 512`. The coordinator has already seen their sources,
  performance measurements and notes. Treat this as a retrospective
  comparison. No development on their compiled functions.
- After the freeze, ask four new independent AI authors to implement
  two frame decoders and two warehouse validators in ordinary C.
  Give each only the corresponding kit, a fifteen-minute limit and
  no access to the checker, other sessions or network. Authors may
  test and revise their program before submission. Give no scoring
  feedback. Use the same compiler options and the task's fixed wrapper.
  Use `N = 4096` for frames and `N = 9600` for warehouses.
- Freeze the four submissions before scoring. Retain all attempts.
  Require the requested behavior, an unchanged build and a passing
  model replay. An invalid or missing program cannot earn a success.
  Report author failures separately from analysis refusals. This is
  an AI feasibility test and supplies no human productivity data.

## Scoring

Choose one primary checker before opening the comparison. The same
analysis must supply all counted results with only the bytes and `N`.
Record independent cross-checks separately. Reject unsupported modules,
unproved loops, unknown solver answers and failed analyses. Count an
analysis as successful only if it returns a positive finite instruction
bound below 2³² at every length and passes all metered replays. Report
analysis time and the number of lengths where the result is no larger
than the paired Lorenz ceiling. The primary price comparison uses
**deployment ceilings**. Report the value of sharper length-specific
information separately.

1. Include negative controls with a reachable cycle that can reset
   its counter, take a zero increment, wrap past its limit or run to
   an unchecked payload value. Require refusal. Include terminating
   controls so rejecting every loop cannot pass.
2. Exercise all [969 funded policy requests](../suppliers/cases.mjs)
   and the 1,541 denials per supplier. Use the proposed ceiling as the
   meter limit for lengths in range. Use the existing external limit
   only for out-of-range probes. Compare with the same model and bare
   Wasm. Repeat on both fresh tasks with their independent models.
3. Any accepted unbounded control, reachable path over a reported
   bound or disagreement caused by the instrumentation invalidates
   the run. Investigate before trusting any coverage result.

## Decision before testing

- At least **6/8** payment suppliers and **3/4** fresh programs checked,
  at least **6/8** payment ceilings no higher than the paired Lorenz
  deployment ceiling, and no false acceptance found. Move the next
  assurance effort to a proof of the ordinary Wasm analysis. Stop
  treating a new deployment language as necessary for this metric.
- At most **3/8** payment suppliers checked, or achieving coverage
  requires rewriting their C. Prefer source-supported pricing for
  now and identify the obstruction. This is evidence about one
  checker. Other approaches may do better.
- Other outcomes are inconclusive. At most one identified general
  change can be tried as a separate follow-up. Preserve and report
  the original results. New evidence is required for broader claims.

Regardless of outcome, keep the independent research questions about
exact resource profiles under memory refusal and about guarantees
stronger than a cost bound.
