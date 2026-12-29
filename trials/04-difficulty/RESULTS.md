# What is easy, what is hard and what gets in the way

Three AI models attempted the 86 tasks in the [plan](README.md), in fresh
sessions with the guides and no tools. There were 441 sessions, then 147 more for Haiku.

* **Opus 5.6 passed 147 of 147 and Sonnet 5.6 passed 145 of 147**, on the first
  attempt. That includes exact budgets for generated programs of 320 statements.
  For these two models no skill we tested is hard.
* **Haiku 5.5 passed 95 of 147** in a corrected second run, after 87 in the first.
  Its failures show which skills are harder.
* The main pain points are **gaps in the guides, a few unhelpful messages and
  two places where the checker is less precise than the reader**.

The tasks are small and fully specified. They do not test designing an
application, and no person has taken them.

## Correction

The first prompt told authors they could "reason before the first marker". A Haiku
safeguard can take that sentence for a request to reveal its private reasoning and
stop the answer. In the first run Haiku declined 18 tasks. We removed the sentence
and repeated **all** 147 Haiku sessions with the same checker and guides. It then
declined none.

The first version of this report called `exact-run` and `kernel-price` hard. **That was
wrong.** The rest of the picture held. Overall, 21 tasks changed from fail to pass and 13
from pass to fail, so the total could have moved this much by chance. The figures
below use the second run and show the first beside it.

## Easy and hard for the weakest model

First attempts by Haiku. Opus and Sonnet passed six of six everywhere, except
Sonnet's five of six on `kernel-price` and `spending`.

| Rating | Skill | Second run | First run |
| --- | --- | ---: | ---: |
| Easy | Write a kernel, repair from a message, final data from promises (`outcomes`) | 6/6 each | 6/6 each |
| Easy | Loop budgets (`loop`) | 6/6 | 5/6 |
| Easy | Exact steps of one run (`exact-run`) | 6/6 | 2/6 |
| Easy | Every memory size of a short program (`every-size`) | 5/6 | 6/6 |
| Easy | Inferred kernel prices (`kernel-price`) | 5/6 | 1/6 |
| Easy | Provider bodies, resumable owners | 5/6 each | 4/6 each |
| Mixed | Contract strength (`contract`) | 4/6 | 6/6 |
| Mixed | Replacement checks (`replacement`) | 4/6 | 5/6 |
| Mixed | Straight-line budgets, spending ranges | 4/6 each | 4/6 each |
| Mixed | Write a client | 3/6 | 6/6 |
| Mixed | Several skills in one program (`composite`) | 12/24 | 10/24 |
| **Hard** | Prices that depend on array length (`sized`) | 2/6 | 1/6 |

Six runs per skill are few, and the two runs show how much they vary. Treat only
`sized`, `composite` and long programs as clearly harder for Haiku.

### Length

| Statements | Budget, Haiku (second, first) | Every size, Haiku (second, first) | Opus and Sonnet, both |
| ---: | ---: | ---: | ---: |
| 10 | 2/3, 2/3 | 3/3, 3/3 | all |
| 20 | 1/3, 1/3 | 2/3, 2/3 | all |
| 40 | 3/3, 3/3 | 0/3, 0/3 | all |
| 80 | 1/3, 0/3 | 0/3, 0/3 | all |
| 160 | 0/3, 0/3 | 0/3, 0/3 | all |
| 320 | 0/3, 0/3 | not asked | all |

Haiku breaks down between 40 and 80 statements for budgets, and between 20 and 40
for every memory size. The other models show no limit up to the longest program.
Their replies contain intermediate totals, and the prompts contain no answers.

### Writing and repair

In the second run Haiku failed 17 first attempts at writing tasks. One round with the
checker's message fixed 10, and a second round fixed three more. In the first run it was
12 and one of 18.

| Cause of the first failure | Second run |
| --- | ---: |
| Syntax, types or ownership | 10 |
| A promise or budget that could not be proved | 4 |
| Accepted, but gives the wrong result | 2 |
| Ignored an instruction | 1 |

Five of the ten forgot `seal`. The first run shows the same habit three times, along
with `as b` for `as (b)` and `repeat len(xs)` in a procedure, where only kernels allow it.

## Pain points, most costly first

1. **A correct program fails with a message that seems to contradict itself.**
   This is the composite task Haiku finished least often, once in six tries. It added a `delivers`
   clause nobody asked for and read `cannot prove drops=[[1,1,1,0,403]]`, followed
   by a known suffix of `[[1,1,1,0,403]]`. The missing reason is that a replacement
   library may drop private arrays. Without that clause, **seven of the 15 failed
   programs from both runs would be accepted**.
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

The checker now uses conservation for portable spending, so `spending-2` reports `1..7`.
That fixes point 4. Still open, in the order we would do them

* Say that a replacement may drop private arrays when a complete list fails.
* On `has type X, expected Shop`, suggest `seal` if `X` is the representation.
* Accept `call f(a) as b;`, or suggest the parentheses.
* Price a loop over `len(a) / w` by its real visit count.

## Predictions made before the runs

| Prediction | Outcome |
| --- | --- |
| Opus passes nearly everything except the longest programs | It passed those too |
| `every-size`, `exact-run` and `sized` are hardest for the others | Right only for `sized`, and only for Haiku |
| Syntax causes most first writing failures | 10 of 17 for Haiku |
| One round of feedback repairs most of them | 10 of 17, and 12 of 18 in the first run |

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
confidence and comment. [`runs/second/sessions.jsonl`](runs/second/sessions.jsonl) holds the
corrected Haiku run. To rebuild the tables, run this from this directory.

```sh
python3 -B report.py runs/first/sessions.jsonl
python3 -B report.py runs/second/sessions.jsonl
```
