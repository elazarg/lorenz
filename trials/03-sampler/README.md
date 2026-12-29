# A two-channel sampler

**Status** · Prepared for a new author. The reference solution calibrates
the exercise. It was written by the designer. There is no participant
result here.

Can someone with only a public interface and Lorenz's guides predict the
price, both debits and the delivered samples before trying the checker?
The [brief](design/Brief.md) fixes the task. The design deliberately
separates three possible failures.

| Observation from the first attempt | What to investigate |
| --- | --- |
| Wrong allocation of the two shares or lost ownership on shortage | The meaning of delegation and the syntax of the two outcomes |
| Right charges and words, but a wrong hand price | The composition rule and whether the public price gives enough information |
| Right charges but a wrong promise about every dropped array | Whether the author distinguished returned data from private releases |

## Predictions and controls

With five ticks and nine energy units, delegate three and five
respectively. Each accepted frame debits one and two. The first
two calls should succeed and the last should refuse. Two independent
orders of checking the accounts should agree about this, even though
one drops a temporary on every call. We expect the public interface
to suffice for the final array, including the two returned balances.
Requiring a complete release list should distinguish the providers.

A third provider will swap the two samples on success. We expect it
to fail its data clause. Give it a weaker clause and the same price.
It should then check on its own and preserve both charges, but fail
as a replacement. These controls are a condition of a valid exercise.

The reference hand calculation predicts a price of 109 steps, 30 cells
and one frame using public constants of 24 steps and ten cells per
sample call. Record and explain any discrepancy before collecting a
participant's answer.

The first version of this exercise predicted 42 cells. The checker and
guides have since gained a [storage rule](../../docs/Portable.md#compose-the-whole-pool)
that returns temporary cells after a call, so the reference was
recalculated. The new calculation follows the guide but was written
after seeing the checker's answer. It calibrates the scorer and is no
evidence that an author can predict the price. Nobody attempted the
first version.

Check all components at the proposed limit and
one unit below. Compare both providers at the same limit. Lower the
caller's grant ceiling even when the debit is affordable.

## Primary outcome

Before feedback, a new author must submit a single client and a
prediction with a hand calculation. A first-attempt pass requires all
of the automatic checks and a separate review of the construction and
reasoning. Record the first failing stage as well as the raw answers.
Keep the original submission even if a repair succeeds. One pass is
evidence for this task alone. A failure to reproduce the reference or
a faulty control invalidates the run.

## Repeated runs

An AI author can pass once and fail the next time on the same packet.
A single run cannot estimate how often. For each author configuration
(model, version, settings, tools and time allowance):

1. Fix the number of runs before the first one. Use at least ten. Do
   not stop early or add runs after seeing a score.
2. Start every run from a new context and an identical packet. Give it
   no memory, network, checker or files outside the packet. The
   reference has been public in this repository since December 2026.
   Report the model's training cutoff beside that date.
3. Score every run, including those that time out or omit a file. Only
   a failed calibration or control excludes a run. List each exclusion.
4. Report passes out of runs with an exact 95% binomial interval. Ten
   passes in ten runs support a rate of at least 69%, and five in ten
   anything from 19% to 81%. Also count the runs whose budget line, data
   line and `complete` answer were each right. The scorer stops at its
   first failure, so read these from the saved predictions.
5. Hide the author configuration from the manual reviewer. Report the
   automatic and manual results separately.

These rates describe one exercise. More runs of it do not show how an
author would do on a different task.

## How to run it

Use the pinned toolchain and a new submission directory. From the
repository root, check the instrument before sharing the exercise.

```sh
lake build
t=trials/03-sampler
sha256sum -c "$t/SHA256SUMS"
lake env lean "$t/score/Calibration.lean"
python3 -B "$t/score/replay.py"
python3 -B "$t/score/controls.py"
```

The guides keep changing on `main`, so run the exercise in a separate
clone at the revision that froze it:

```sh
git checkout "$(git log -1 --format=%H -- trials/03-sampler/SHA256SUMS)"
```

Record the revision, toolchain, local binary digest and any local
changes. The [manifest](SHA256SUMS) covers the task, both provider
sources, the public guides, the scoring code and the reference. Keep
the measurement on the same checker build for all authors.

1. Give the author only a fresh public packet. The command below
   writes the brief, the generated interface and six Lorenz guides. Links
   outside the packet are reduced to their text. The packet contains
   neither provider nor reference code. Keep this page, the study
   report and the rest of the checkout outside that context.
2. Use a fresh author who has not seen the exercise. Record the time
   allowance and any tools available in advance. Collect `client.lor` and
   `Prediction.md` before giving feedback. Preserve the originals.
3. The scorer works in a temporary directory and prints the digest of
   each file. Keep the output with the unchanged submission. The
   scorer executes the reference first, then checks the participant's
   copy. It stops at the first failed check. Use a separate manual
   reviewer for the construction and reasoning.

```sh
trial=$(mktemp -d)
python3 -B "$t/score/replay.py" --public "$trial/public"
```

After receiving a submission, set `submission` to the directory
containing the two files.

```sh
python3 -B "$t/score/replay.py" --submission "$submission"
```

For repeated runs, set `runs` to a directory with one subdirectory per
submission. Results go to a separate directory.

```sh
scores=$(mktemp -d)
for run in "$runs"/*/; do
  name=$(basename "$run")
  if python3 -B "$t/score/replay.py" --submission "$run" > "$scores/$name.txt" 2>&1
  then echo "$name pass"; else echo "$name fail"; fi
done
```

### What to review

For the construction, confirm the client does only the requested
operations, delegates the specified shares, keeps the same handle
through all three visits and reads both balances at the end. For the
calculation, check each price contribution including failed attempts,
the peak and the reuse of a frame. Check that both exits and both
balances follow from the guards and conservation. Finally check the
argument about earlier releases. A correct number without a derivation
fails this part. Report construction and calculation errors separately.

### Calibration results

The [reference client](reference/client.lor) and [hand prediction](reference/Prediction.md)
passed all 30 queries including seven checks on the providers themselves.
The estimate agrees with the prediction. Both implementations pass at
109 steps, 30 cells and one frame and return `[97,11,29,31,13,3,5]`.
[Provider A](design/a.lorlib) checks ticks first.
[Provider B](design/b.lorlib) checks energy first and drops a temporary
on every visit. Both have the same [public listing](design/Interface.txt).
The weaker swapped-channel variant passes the charge check but
produces `[97,29,11,13,31,3,5]`. The [scorer](score/replay.py)
constructs both defects from A in a temporary directory.

The [Lean calibration](score/Calibration.lean) loads the source texts
and binds B's procedures to the original client. `Sampler.compatible`
checks that all three A signatures have an implementation in B.
`Sampler.both` proves that 17 cells is the least threshold for each
implementation's full release goal with the given draw and frame
limits. A releases just the log. B releases three empty arrays before
the same log. At every size from 30 cells up, `Sampler.boundary`
establishes the public bill, the final array and the impossibility of
one full list across all conforming providers. The proof concerns Lorenz's
interpreter on those texts. It leaves selection of the files and the
author's reasoning outside the claim.

The [scorer controls](score/controls.py) check packet contents and
overwrite protection. They accept a renamed local and reject 17
changed submissions, including a larger delegation with identical
debits. The scorer cannot tell whether an author reasoned independently.
This is why the protocol requires a separate first submission and a
review.
