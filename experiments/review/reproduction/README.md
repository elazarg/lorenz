# Can a new author use the published guarantees?

This is a small diagnostic pilot. It complements the
[plugin study](../../../trials/05-plugins/README.md) with an actual
release, a fresh binary workload and a host-side decision under two
budgets. The tasks and score below are fixed before the authors start.

See the [recorded release](PIN.md) and [all four submissions and scores](RESULTS.md).

## Protocol

Use the first verified Linux x86-64 download containing the baseline
replay and direct trace fixes (at or after `a5b7077`). Record the
archive checksum and embedded commit before starting. Check the archive
and unpack a separate copy for each author.

- [Instrument packet](FEED.md) asks for a Lorenz program, predictions
  about space and one emitted word array, and atomic rejection of bad
  records. The maximum packet fills the entire memory page with its
  largest possible output.
- [Dispatch client](CLIENT.md) asks for resource and effect predictions
  and a JavaScript adapter. The adapter must decide whether to acquire
  the input, choose a certified policy and preserve the old audit on
  failure. It uses the published planner and worker.

Run two independent AI sessions per task. Give each a fresh context,
one task, the unpacked release and directions to read only the named
public material. Allow the packaged checker, host and ordinary local
tools. No other checkout, network, assistance or access to this scoring
file. This is instruction-based separation in a shared environment.
The authors are using the same model. No human or comparison-language
claims can be made from these four sessions.

Save predictions before writing code and the first submission before
compiler or runtime feedback. Allow at most 12 minutes of elapsed time
per session including reading and local testing. Stop on submission.
Retain the last files at timeout. Record elapsed time to submission
and the first observed successful local test if available. Count a
missing file as a failure. Report every attempt, including failures,
and keep the first and last programs and predictions. Give no feedback
from scoring until all submissions are frozen.

## Score

Score prediction fields independently by exact value. Score each
program twice, on the first and final submission. A pass requires
every case. Compilation, certification or import failure fails the
whole submission. Report case counts for debugging. A thousand
calls to the same program represent one submission.

- **Feed** uses 36 fixed packets and 128 deterministic generated
  packets. For each, try acceptance, sink refusal, zero credits,
  one step short and one cell short (one frame short when cells are
  zero). Check status, credits, callback count and all offered words.
  Compile once per submission and certify the same bytes at each length.
  Report code size, grant and operation ceiling at the full page.
- **Client** uses 29 requests, including incompatible installation
  limits, short grants along each axis, empty inputs, mismatched length,
  missing entries, a bad total, a malformed wire, refusal and exact
  fill. Check selection, receipt, payload acquisition, offers, final
  audit and caller data. The planner's published quote supplies the
  exact and adjacent grants. This measures use of the interface.
  [Independent checks](../batch/README.md) cover the worker itself.

Before the runs, local controls on `a5b7077` passed 820/820 and 29/29.
A strict comparison in place of an inclusive threshold passed 812/820.
A dispatch that acquires even when denied passed 18/29.

## Replay

Review any submitted code before executing it. Copy the prediction,
first and final submissions to an unpacked release. With Node.js 22,
run the [scorer](check.mjs) from a checkout. Set `dir` to that release
directory and choose `feed` or `client` for `task`.

```sh
node experiments/review/reproduction/check.mjs "$dir" "$task" first
node experiments/review/reproduction/check.mjs "$dir" "$task" final
```

Publish the first counterexample for any failed program. If the
brief omitted a required behavior, identify the omission and keep
the original score. Make changes to the language or guides in a
separate step and test the same unmodified submissions again.
