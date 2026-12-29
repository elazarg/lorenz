# Authors can build plugins and replace each other's libraries

Three AI models wrote working plugins from descriptions, replaced libraries
they could not see, and designed plugins of their own. The rules were set in the
[plan](README.md).

| Stage | Opus 5.6 | Sonnet 5.6 | Haiku 5.5 | After repairs |
| --- | ---: | ---: | ---: | ---: |
| Build from a description | 14/14 | 14/14 | 13/14 | **42/42** |
| Swap the library, client unchanged | 14/14 | 14/14 | 12/14 | **42/42** |
| Design your own | 3/3 | 3/3 | 3/3 | **9/9** |

The first three columns count first attempts, made without running the checker.
Each of the three failures was a price above the promised budget, by one step in one
case and by more than double in another. One message from the checker was enough to fix each. **No program that passed the
checker gave a wrong answer** on any generated input, including the
set never shown to authors.

## What this supports

* **The contract is enough to replace a library.** Each new library ran at the old
  client's exact quote and was denied with one step or one cell less. The new
  libraries were real rewrites. One of 42 was the same text as the old one, and the
  median similarity was 73%.
* **Budgets can be set by hand.** Opus and Sonnet asked for a median of 34 to 40% more
  steps than the checker could prove for the same library, and Haiku for 13%.
  That slack is what makes a later swap possible. Haiku's tighter promise of
  `36*n + 16` caused one of the two swap failures. The other missed by one constant step.
* **The language has a natural first use.** We asked for the most useful plugin the
  author could think of. All nine check data from a source that is not trusted and
  then release it or refuse it.

| Author | Plugins they designed |
| --- | --- |
| Opus | Three versions of a payout gate: merge payments per payee, then release the batch only within limits |
| Sonnet | Strict text checks: make text safe for logs, count and decode UTF-8, escape control characters |
| Haiku | Two checksum gates and a range-and-order check on readings |

The sources and examples are in [`runs/first/own`](runs/first/own).

## What the language needs next

Each author named a construct they wanted and could not write. Eleven of 93 wanted
nothing. We tested the requests on the checker, and none of these exists in streams.

| Request | Sessions | Why it matters |
| --- | ---: | --- |
| Leave a scan early (`break` or `return` in `for`) | 37 | Bad input is still read to the end. Searches cost the full `n*n` |
| `else if`, or a `match` on a word | 25 | State machines nest deeply |
| An output bound that spans several visits | 23 | Holding back three digits proves `n + 3` or `4*n + 3` for an output of exactly `n` |
| `&&` and `\|\|` | 18 | Mostly Haiku. `&` works on comparisons, but the guides never showed it in a stream |
| A counted loop that emits | 14 | Run-length decoding needs eight written-out copies |
| Scan only a prefix, or read back the output | 10 | Removing duplicates |
| Position or indexed access | 8 | Manual counters |
| A second input array | 3 | Few sessions, but **every** Opus payout gate wanted a list of approved payees |

The counts come from a keyword search, so they are approximate.

Our order would be

1. `else if` and a documented way to combine tests. Small changes that help nearly
   every plugin.
2. `break` in stream scans. The proved ceiling can stay the same while real work falls.
3. A second read-only input, or indexed reads, in plugins. Without a policy table
   the payout gate stops short of what its users would need.
4. A counted `repeat` with `emit`, together with a way to prove an output bound across
   visits.

## Predictions made before the runs

| Prediction | Outcome |
| --- | --- |
| Opus and Sonnet pass at least nine of ten builds | All 28, on the first attempt |
| `redact` and `unpack` have the loosest budgets | Broadly. For 100 words, `redact` ranged from 2,836 to 16,484 steps and `unpack` from 504 to 900 cells |
| Swaps fail because of price, not behaviour | Both failures were price |
| Top wishes: indexed access, early exit, counted loop | Early exit was first. The other two were lower than expected |

## Limits

* The seven applications are small, at most a few dozen lines, and precisely described.
  Vague requirements, long programs and changes to a requirement are untested.
* The same model wrote the first library and its replacement, in separate sessions.
  Different models may disagree more.
* Own designs were tested only on their author's examples. A checksum gate is not a
  security feature, and nobody outside has judged whether these plugins are useful.
* The study's designer is the same model as one of the authors. No person took part.
* The checker was built from commit `57b268f`.

## Data

[`runs/first/sessions.jsonl`](runs/first/sessions.jsonl) holds every reply, message,
confidence and wish.
