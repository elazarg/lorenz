# How much work does leaving a scan save?

The original comparison uses `--baseline`, with `trace --wasm` on those bytes.
Run from the repository root with a built compiler, Node, `wasm2wat` and `wat2wasm`.

```sh
python3 -B experiments/review/break/check.py
python3 -B experiments/review/break/trial_costs.py
```

The [author study](../../../trials/05-plugins/RESULTS.md) recorded 37
requests for early exits. The [baselines](baseline) combine two submitted
libraries and their clients into single files, renaming the exported
function in each. These are the second self-designed readings submission
by Haiku and that model's first build of `distinct`. The [controls](controls)
simplify the decision logic while retaining full scans. The last column
uses the same admission quotes with [early rejection](../../../examples/plugins/readings.lor)
and [early success](../../../examples/plugins/distinct.lor).

## Dynamic Wasm instructions per call

| Input | Original | Simplified full scan | With `break` |
| --- | ---: | ---: | ---: |
| 4,096 valid readings | 151,599 | 135,215 | 135,215 |
| First reading bad | 151,594 | 135,210 | 56 |
| Middle reading bad | 151,596 | 135,210 | 67,640 |
| Last reading bad | 151,596 | 135,210 | 135,191 |
| 256 identical words | 1,777,980 | 1,058,876 | 10,812 |
| 256 unique words | 1,714,995 | 1,322,291 | 731,187 |

The checked guest and a copy instrumented with three counters each
receive 27,066 requests across the six deployments. The test checks
denial, credits, refusal, observed payload, scratch writes and input
preservation. It compares instrumented visits with independent counts
and the compiler's `trace` on selected inputs. Instrumentation is for
testing only. Only the unmodified guest is certified.

Early rejection reads exactly through the first failing word, with no
saving in the all-valid case. Searching each time for the first copy
of a word reads 512 words on 256 equal items including the outer loop.
It still reads 33,152 on 256 unique items, so the worst case remains
quadratic. The input region remains reserved even on an early exit.

## Instruction ceilings

A first structural estimate for the readings validator charged every
visit for a possible exit, its skipped suffix and the next test. It
gave 147,503 instructions. The [path calculation](../../../Lorenz/Plugin/ExitCost.lean)
keeps two numbers for each block, its peak and the largest charge on
a path that continues. With no continuing path even a million-visit
scan executes at most one visit. Only the last visit can use an exit.
For readings the new ceiling is 135,215, attained by the all-valid
case above. For distinct the ceiling falls from 1,517,875 to 1,452,339.
The checker still treats separate comparisons independently.

`Code.spent_le_ceiling` proves the price covers the metered execution.
`Code.ceiling_le` proves it cannot increase the structural bound. Neither
the binary nor its stack or control limits change.

## A separate estimate from the published generators

`trial_costs.py` uses 802 inputs per application from the study. It
calculates how many reader visits could be avoided if the code exited
at the first detectable error or first match. It checks the decision
against each task's model. It does not measure guest instructions.

| Workload | Full visits | Visits through decision | Reduction |
| --- | ---: | ---: | ---: |
| UTF-8, 448 invalid inputs | 4,223 | 2,264 | 46.4% |
| Records, 383 invalid inputs | 3,571 | 2,421 | 32.2% |
| Distinct, inner visits on all inputs | 146,783 | 22,830 | 84.4% |
