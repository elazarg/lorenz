# Results of ten runs by Claude Opus 5.6

**All ten first answers passed the automatic scorer, and all ten passed a
separate review.** The exact 95% interval for the success rate of this
author on this exercise is 69% to 100%. The [plan](PLAN.md) was committed
before the first run.

| Measure | Result |
| --- | --- |
| Automatic pass | 10 of 10 |
| Correct budget line, `109 30 1` | 10 of 10 |
| Correct data line | 10 of 10 |
| Correct `complete` answer | 10 of 10 |
| [Review](REVIEW.md) of construction, calculation and releases | 10 of 10 on each |
| Runs restarted or excluded | 0 |
| Time per run | 42 to 54 seconds |

Every author derived the 30 cells with a running count. The reviewer noted
two harmless loose bounds, in runs 01 and 09. Both leave too many cells
charged after the last array is dropped, which does not affect the peak.

The plan predicted that most failures would be in the cell count. There
were no failures.

## What this does not show

- It is one exercise. The ten runs measure how consistently this model
  solves it, not how it would do on another task.
- The exercise is too easy to find the limit of this model. A harder task
  or a weaker model is needed to learn where authors go wrong.
- No comparison was made with an author who lacked the interface prices or
  the worked examples, so the runs do not show which part of the packet helped.
- The assistant that prepared the exercise's current reference is the same
  model as the authors and the reviewer. No person has reviewed the answers.

## Files

Each numbered directory holds one unedited `client.lor` and `Prediction.md`,
the scorer's output and the run's time and token count. [`run.py`](run.py)
is the script that collected them. The scorer, checker and packet came
from revision `af01aed`.
