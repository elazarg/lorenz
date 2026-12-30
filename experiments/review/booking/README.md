# Can another supplier meet a contract you choose?

The [previous author pilot](../reproduction/RESULTS.md) gave everyone
a narrow task with most choices already made. Here the caller knows
two reader lengths and must book 256 replenishment requests within a
single shift allowance. A second author gets only the public interface,
client and business rules.

**Decision before the trial.** If at least three of the four unaided
pairs pass, with at least two successful swaps using different control
flow, try this on a larger sample. If zero or one pass, investigate the
first failing stage. Two passes or nearly identical solutions are
inconclusive. A gain of at least two pairs with guide pointers warrants
a separate test of discoverability. Eight AI pairs cannot estimate
human performance or establish a causal treatment effect.

## Calibration

Use the [same pinned Linux download](../reproduction/PIN.md) as the
earlier pilot. Check the digest before extraction. Two preliminary
authors independently wrote a scan with early exit and one carrying
a validity flag across all rows. For the joint control we standardize
the spelling of `onHand` and keep the first author's client. Neither
author participates in the scored handoffs.

Run `node experiments/review/booking/calibrate.mjs "$release"` with
`release` set to the unpacked directory. The [control](control/) books
8,163,328 steps per shift, leaving 225,280. Both images use one page
and reserve the same source grant. The early-exit image costs at most
7,701,999 guest instructions and the full scan 8,524,523. Reserving
the largest request on all 256 calls would overspend.

Two controls isolate different failures. On six bin words and one
hold, 161 steps suffice after substituting the cheaper declaration
under an inherited price. The original denies those steps. Under
the fixed 202-step client both deny 161. A third supplier that
always returns zero **passes the resource check** under the fixed
client and fails the business rules. We use it only to probe
admission, never as an acceptable supplier.

## Design

- Give eight fresh AI sessions [the rules](RULES.md), [the design
  task](DESIGN.md) and separate, clean extractions. Sessions 1, 4,
  5 and 6 also receive [a guide map](GUIDES.md). This assignment was
  drawn before starting with `random.Random(0xB00C).sample(range(1,9),4)`.
  Everyone has the same guides in the archive.
- Freeze each final client. A fresh supplier gets [the rules](RULES.md),
  [the supplier brief](SUPPLY.md), the frozen client and the output of
  `./lorenz interface bins.lorlib`. Supply the same guide condition
  to both authors in a pair. Withhold the first body, booking rule,
  notes, scores and other submissions. A missing client or unreadable
  public interface ends that pair as a failure.
- Give each author up to 15 minutes or until submission. Save first
  files before compiler feedback. Preserve first and final files,
  including failures and missing items. Use the same model, no network,
  other checkout, help or hints about the grader. Separation is by
  instruction on one machine. Elapsed times include contention.
  Review submitted JavaScript before executing it. Keep all scores
  private until the submissions are frozen.

## Score

The primary outcome is the **final pair**. Require all of the following.

1. Both libraries export the agreed stream, fit the one-page target and
   certify against the unchanged client. Require identical admission
   gates under the actual swap and under the cheaper negative control.
   Record `--same` separately. Its proof procedure may be incomplete.
2. The booking rule matches the deployment at all 1,238,529 in-range
   length pairs, rejects the oversized probes, and fits the five shift
   corners. Test each positive dimension one unit short in actual Wasm.
   At the quoted grant require a validation reply for a partial row,
   or inspect the extracted gates up to the first input read for complete
   nonempty rows. Check the empty case directly. Independently certify
   the card at the five corners, 32 seeded lengths, edges and message
   sizes. Review that it uses only lengths and handles all oversizes.
3. Both images agree with an independent model on 24 fixed and 96
   seeded messages. Include malformed inputs, duplicates, late errors,
   oversized arrays, short grants, missing credits and sink refusal.
   Check statuses, all payload words, ordered calls and credits.
   Inspect that valid streams return exactly 1. The ordinary publication
   interface can treat other nonzero words alike. These are sampled
   contents even when the length checks are exhaustive.

Count a missing required program as a failure. Record first versions
separately. Use the first designer's own files for their first check.
Use the final designer's files for both supplier checks. Report the
first missed requirement, even if later tests would also fail. If a
supplier misses the budget, try it under its own price for diagnosis
only. Classify a control-flow difference by a changed scan, early
exit, loop nesting or branch structure. Renaming and algebraic changes
alone do not count.

## Replay

Verify `TASK.sha256` from this folder. Review submitted JavaScript
before running it. Put the chosen `bins.lorlib`, `client.lor`,
`booking.mjs` and optionally `swap.lorlib` in a fresh extraction.
Run `node check.mjs "$release"`. A base-only run can diagnose a
designer. A successful pair requires a supplier and the manual checks
above. The [checker](check.mjs) never rewrites the submitted files.
