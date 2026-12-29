# What is easy, what is hard and what gets in the way

Three AI models attempted the 86 tasks in the [plan](README.md), in 441 fresh
sessions with the guides and no tools.

* **Opus 5.6 passed 147 of 147 and Sonnet 5.6 passed 145 of 147**, on the first
  attempt. That includes exact budgets for generated programs of 320 statements.
  For these two models no skill we tested is hard.
* **Haiku 5.5 passed 87 of 147.** Its failures show which skills are harder.
* The main pain points are **gaps in the guides, a few unhelpful messages and
  two places where the checker is less precise than the reader**.

The tasks are small and fully specified. They do not test designing an
application, and no person has taken them.

> **Correction, 29 December 2026.** Our prompt told authors they could "reason before
> the first marker". A Haiku safeguard can take that sentence for a request to
> reveal its private reasoning and stop the answer. Some of Haiku's 18 declined
> answers were therefore caused by our wording. We are repeating all 147 Haiku
> sessions without that sentence. Until then, read the Haiku figures as too low.

## Easy and hard for the weakest model

First attempts by Haiku. Opus and Sonnet passed six of six everywhere, except
Sonnet's five of six on `kernel-price` and `spending`.

| Rating | Skill | Passed |
| --- | --- | ---: |
| Easy | Every memory size of a short program (`every-size`) | 6/6 |
| Easy | Final data from promises (`outcomes`), contract strength (`contract`) | 6/6 each |
| Easy | Write a client, write a kernel, repair from a message | 6/6 each |
| Easy | Loop budgets (`loop`), replacement checks (`replacement`) | 5/6 each |
| Mixed | Straight-line budgets, spending ranges | 4/6 each |
| Mixed | Provider bodies, resumable owners | 4/6 each |
| **Hard** | Exact steps of one run (`exact-run`) | 2/6 |
| **Hard** | Prices that depend on array length (`sized`) | 1/6 |
| **Hard** | Inferred kernel prices (`kernel-price`) | 1/6 |
| **Hard** | Several skills in one program (`composite`) | 10/24 |

Six runs per skill are few. Six of six is compatible with a true rate as low as
54%, and one of six with a rate as high as 64%.

Two adjustments would favour Haiku. It **declined** 18 tasks. In nine of those
replies it said a safety classifier had stopped an earlier draft, which we could
not verify and which has nothing to do with Lorenz. One `exact-run` answer was
right but written `44 steps`, and the scorer rejected the unit.

### Length

| Statements | Budget, Haiku | Every size, Haiku | Opus and Sonnet, both |
| ---: | ---: | ---: | ---: |
| 10 | 2/3 | 3/3 | all |
| 20 | 1/3 | 2/3 | all |
| 40 | 3/3 | 0/3 | all |
| 80 | 0/3 | 0/3 | all |
| 160 | 0/3 | 0/3 | all |
| 320 | 0/3 | not asked | all |

Haiku breaks down between 40 and 80 statements for budgets, and between 20 and 40
for every memory size. The other models show no limit up to the longest program.
Their replies contain intermediate totals, and the prompts contain no answers.

### Writing and repair

Haiku failed 18 first attempts at writing tasks. One round with the checker's
message fixed 12, and a second round fixed one more. The first failures were

| Cause | Count |
| --- | ---: |
| No file in the reply, mostly declined | 7 |
| Syntax, types or ownership | 9 |
| A promise that could not be proved | 2 |

Of the nine, three forgot `seal`, two wrote `as b` for `as (b)`, and two used
`repeat len(xs)` in a procedure, where only kernels allow it.

## Pain points, most costly first

1. **A correct program fails with a message that seems to contradict itself.**
   This is the only composite task Haiku never finished. It added a `delivers`
   clause nobody asked for and read `cannot prove drops=[[1,1,1,0,403]]`, followed
   by a known suffix of `[[1,1,1,0,403]]`. The missing reason is that a replacement
   library may drop private arrays. Without that clause, **four of its seven
   submitted programs pass**.
2. **Rebuilding a choice or a sealed pair.** The guides described `left a T;` in one
   table row. Opus raised this in 21 sessions, and Sonnet and Haiku in 12 each.
   It also caused the forgotten `seal`.
3. **Prices that depend on length.** For `sized`, authors must decide which length
   each call uses. For a loop over `len(a) / 2` positions the price still counts
   `n` visits, which no guide said. Sonnet lost a task to this.
4. **Portable spending ignores conservation.** In `spending-2` the client always
   spends at least one unit, and the checker reports `0..7`. Sonnet and Haiku
   answered `1..7`, which is true of every real run. This was the only wrong answer
   given with at least 80% confidence.
5. **Small facts missing from the price tables.** The hidden loop counter costs
   no cell (51 sessions mention it), `trim` costs three steps on an empty array (26),
   and the portable table had no rows for `if` or `for`.
6. **Two guides disagreed.** `Quotas.md` gave 25 cells where `Portable.md` and the
   checker give 23. Opus mentioned it in 15 sessions.

The counts come from a keyword search of the authors' comments, so they are
approximate.

## What we changed, and what we suggest

The guides now cover points 2, 5 and 6 and explain the rules behind 1, 3 and 4.
Every added rule was checked against the current checker. The scored authors saw
the old text, so whether the changes help is untested.

Still open in the checker, in the order we would do them

* Say that a replacement may drop private arrays when a complete list fails.
* On `has type X, expected Shop`, suggest `seal` if `X` is the representation.
* Use conservation for the lower end of portable spending.
* Accept `call f(a) as b;`, or suggest the parentheses.
* Price a loop over `len(a) / w` by its real visit count.

## Predictions made before the runs

| Prediction | Outcome |
| --- | --- |
| Opus passes nearly everything except the longest programs | It passed those too |
| `every-size`, `exact-run` and `sized` are hardest for the others | Wrong for `every-size` on short programs and wrong for Sonnet. Right for Haiku on the other two |
| Syntax causes most first writing failures | Nine of the eleven attempts that contained a file |
| One round of feedback repairs most of them | 12 of 18 |

## Limits

* The study's designer, who also wrote the tasks and this report, is the same model as the
  strongest author. Its own style may suit that author.
* Authors had about 141,000 characters of guides in view. People would not
  read them that way.
* Programs were scored with the checker built from commit `fd556cf`, before
  programs could take host inputs. That newer part of the language is untested.
* A perfect score says these tasks were too easy to find the limit of the two
  stronger models.

The next useful test is open-ended. Ask an author to design and build a small
application, then change a provider or an input it has not seen.

## Data

[`runs/first/sessions.jsonl`](runs/first/sessions.jsonl) holds every reply, score,
confidence and comment. To rebuild the tables, run this from this directory.

```sh
python3 -B report.py runs/first/sessions.jsonl
```
