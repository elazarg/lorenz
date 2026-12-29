# Ten runs by Claude Opus 5.6

Fixed on 29 December 2026, before the first run. It follows the
[repeated-run protocol](../../README.md#repeated-runs).

| Setting | Value |
| --- | --- |
| Exercise | Revision `af01aed`, packet from `replay.py --public` |
| Author | `claude-opus-5-6`, high effort, through Claude Code 2.1.358 |
| Runs | 10, numbered 01 to 10, each in a new session |
| Context | The eight packet files and the instructions in [`run.py`](run.py) |
| Tools | None. No network, checker, files or memory |
| Time allowance | 30 minutes per run |
| Training cutoff | October 2026, as stated to the model. The exercise was first published in December 2026 |

The command-line client adds general instructions, the date and basic
system details to each session. A probe with an unrelated question found no
tools, project instructions or notes. The probe is not one of the runs.

## Scoring

1. The scorer at `af01aed` decides the automatic result of each run. An
   answer that omits a file or exceeds the time allowance fails.
2. If the service returns an error in place of an answer, start that run
   number again. List every such restart.
3. A separate Claude session reviews each construction and calculation
   against the list in the exercise. It sees neither the automatic results
   nor the author's identity. This is an AI review, not a human one.
4. Report the automatic passes out of ten with an exact 95% interval.
   Count correct budget lines, data lines and `complete` answers from the
   saved predictions. Report the review separately.

A pass means the scorer accepts the unedited first answer. The runs all use
one exercise and one author configuration, so they do not estimate success
on other tasks or for other models.

## Prediction

The maintainers' assistant wrote this plan and is the same model as the
authors. It expects most failures in the cell count, because the storage
rule needs a running net after each call, and few in the data or quota
lines.
