# Which guarantees survive composition?

The starting point is `68d08a0`. The first probes were exploratory. They
motivated the following decision rules. Keep those cases as regressions
and report separately on additional cases. A change that makes one
difficult example pass still has to preserve every existing guarantee.

## Client and provider

* Can a caller return two independent results with a provider call
  between them? Vary a private allocation and a private release whose
  value matches a requested result. Release each result as soon as it is
  ready. Require an ordered, portable, exact client result, rejection of a
  wrong first result, and unchanged peak storage as the count grows. Keep
  the complete physical release history independently observable.
* Can the caller tell which header obligations a check establishes?
  Reissue the same header as a command argument. Record differences
  between linked, static and portable checks. Change only the header data
  and require a strict portable check to refuse to certify the changed
  claim. Treat a failed proof search separately from a counterexample.
* Perturb an unrelated array and a stream's accepted width. When a
  smaller published bound suffices, compare the linked run and the
  caller's quote. Any tighter charge needs a proof for every allowed
  binding. Include refusal and early-exit paths.

## Deployment

* Hold the public contract and all promised executions fixed. Change
  provider behavior below the minimum storage. Compare compiled sizes,
  instruction budgets and page counts. Test an explicit deployment
  domain with exact source behavior inside and denial outside. A
  deployment must exhibit a representable successful request. Continue
  checking unrestricted compilation over the entire ABI.
* Exercise useful work after compilation. Reuse the same open word twice
  per iteration through 12 to 128 iterations. Record how the checker cost
  scales. Include an independently changed implementation. Increasing a
  fixed expansion limit cannot establish scalability.
* For the native experiment, compare the modeled instruction subset
  with assembler legality and independent execution. Reject a misaligned
  pair even when the arithmetic checks. Measure acceptance on additional
  expressions separately from the original survey. Count a residency win
  only if the rounded allocation and capacity actually support one.

## Evidence and limits

Rebuild the Lean proofs and audit their assumptions. Replay the existing
language, replacement, library and compiled-code tests. Keep the frozen
author trials unchanged. Record which measurements use a synthetic device,
which use an execution engine and which count abstract source operations.
Do not infer a change in author success rates from compiler tests.

Review the model, syntax, library, inference, linking, validation and
user workflow together. Preserve negative results and identify where
additional evidence would change the decision.
