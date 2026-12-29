# What is hard about Lorenz?

The [sampler exercise](../03-sampler/runs/opus-5.6/RESULTS.md) was passed in ten
of ten runs. It cannot show where authors fail. This study uses 86 small tasks
to estimate **which skills are easy, which are hard, and where the language or
its guides cause the trouble**.

This page was committed before the 441 scored sessions. [Results](RESULTS.md) are in a separate file.

## Tasks

| Group | Tasks | What an author does |
| --- | ---: | --- |
| Basic prediction | 9 skills × 3 | Work out one kind of answer by hand |
| Basic writing | 5 skills × 3 | Write or repair source that the checker accepts |
| Contract | 1 skill × 3 | Decide whether a promise follows, and name the missing clause |
| [Composite](composite.py) | 8 | Combine several skills in one program |
| [Length ladder](ladder.py) | 33 | Answer the same two questions about generated programs of 10 to 320 statements |

| Basic skill | Question |
| --- | --- |
| `straight` | Portable estimate with no loop or call |
| `loop` | Portable estimate of a loop around a library call |
| `sized` | Portable estimate when a price depends on an array's length |
| `kernel-price` | Inferred price of a kernel at three lengths |
| `exact-run` | Exact steps and peak of one run, including array growth |
| `every-size` | Exact minimum steps at every memory size |
| `spending` | Range of units that any conforming library can spend |
| `replacement` | Whether a replacement library is accepted, and why not |
| `outcomes` | Final array that follows from a library's promises |
| `client` | Write a client from a description |
| `kernel` | Write a kernel under a price ceiling |
| `provider` | Write a procedure body that keeps published promises |
| `resumable` | The same for an owner with resume and cancel |
| `repair` | Correct a file given the checker's message |
| `contract` | Decide whether a contract is strong enough |

The checker computes the answer to every prediction task. Each writing task has
a reference solution that passes. [`check.py`](check.py) verifies both and
confirms that wrong answers fail.

## Authors

Three models, each at high effort: `claude-opus-5-6`, `claude-sonnet-5-6` and
`claude-haiku-5-5`. The three differ in ability, so tasks that only the
strongest solves count as harder than tasks that all solve. Every run is a new
session with nine guides and one task. It has no tools, network, memory or
project files.

* Each basic task gets two runs per model, which is six per skill.
* Each composite task gets three, and each ladder program one.
* An answer must be right in **every** part to pass. For `every-size` this
  means the exact number at each size up to 3,000 cells.
* After a failed writing task the author sees the checker's or the hidden test's
  message and may try again, twice. First attempts and repairs are reported
  separately.
* Authors state their confidence and what was unclear. Neither affects the score.
* If the service fails, the run is repeated. An author who declines to answer
  fails, and the results say how often that happened.

## How results will be read

Six runs per skill are few. We call a skill **easy** for a model at five or six
passes, **hard** at two or fewer, and **mixed** between. Pain points are ranked by

1. first attempts that fail,
2. writing failures that survive two repairs,
3. wrong answers given with at least 80% confidence,
4. the same complaint made by authors of several tasks.

Grouping the complaints is a judgment made after reading them.

## What was known before

Pilots ran on 34 of these tasks with the strongest and weakest models, and are not
counted. The strongest passed all 34. The first design had only the basic tasks,
and the composite tasks and ladder were added because of that result. The two
longest rungs were added after a second pilot. The middle model was tried on
one task to confirm that it runs.

The assistant that designed the study is the same model as the strongest author.
It expects

* Opus to pass nearly everything except the longest ladder programs,
* `every-size`, `exact-run` and `sized` to be the hardest predictions for the others,
* syntax, not reasoning, to cause most first failures in writing tasks,
* one round of the checker's message to repair most of those.

These are AI authors. The study says nothing direct about people.

## Second Haiku run

Added after the first results. The first prompt contained the sentence "You may
reason before the first marker", which could trigger a safeguard in Haiku. All
147 Haiku sessions are repeated with that sentence removed and everything else
the same, including the checker and guides of commit `2a144c4`. We repeat all of
them because repeating only the failures would raise the score unfairly.
Both runs will be reported. The other two models never declined.

## Run it

```sh
lake build
cd trials/04-difficulty
python3 -B check.py
python3 -B run.py OUTPUT_DIRECTORY
```

A second call with the same directory continues an interrupted run.
