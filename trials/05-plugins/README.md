# Can an author build a plugin, and can another replace part of it?

The [previous study](../04-difficulty/RESULTS.md) used small questions with one
right answer. This one asks for working [plugins](../../docs/Plugins.md). The
description says what a plugin must do. The author chooses the algorithm, the
budget and the split between library and client.

This page was committed before the scored runs. See the [results](RESULTS.md).

## Stages

| Stage | The author sees | The author writes | It passes if |
| --- | --- | --- | --- |
| **Build** | Guides, one worked example, a description | Library and client with a budget | It checks, compiles and certifies, then matches a Python model on unseen inputs |
| **Swap** | Guides, the description, the client and the old library's *public interface* | A new library | It is accepted in place of the old one, the client is unchanged, and the same tests pass at the client's old budget |
| **Own** | Guides and one worked example | A plugin of the author's own design with 6 to 20 examples | It compiles, certifies and reproduces every example |

Swap follows Build. The old library comes from a different session of the same
model, so a budget that is too tight can trap the next author.

## Applications

| Name | Job | Why it is here |
| --- | --- | --- |
| `numbers` | Parse a bracketed list of decimal numbers | Grammar, overflow |
| `utf8` | Decode UTF-8 strictly | Many ways to be invalid |
| `redact` | Hide runs of four or more digits | Must look ahead with only a few saved words |
| `records` | Check and strip length-prefixed records | State across records, checksums |
| `distinct` | Keep the first copy of each value | No random access, so quadratic work |
| `alarm` | Find runs of samples above a limit | Word arguments |
| `unpack` | Expand a run-length code | Output longer than input, with no counted loop in streams |

## Tests

Each binary runs on two sets of 401 generated inputs, about half of them damaged. Each
input runs at the exact steps and cells the plugin quotes for its length, with one
step less, with one cell less, and with no credit. The last three must be denied
or withheld. A failure in the first set is shown to the author. The second set is
never shown.

[`check.py`](check.py) confirms that a reference solution passes every brief, that
a broken one fails, and that a library with a higher price is refused as a swap.

## Protocol

* Models: `claude-opus-5-6`, `claude-sonnet-5-6` and `claude-haiku-5-5`, at high effort,
  in new sessions with no tools, memory or project files.
* Two runs per application and model, so 42 Build sessions and up to 42 Swap sessions.
  Three Own sessions per model.
* After a failure the author sees the message and may try again, up to three times.
  First attempts and final results are reported separately.
* If a model's safeguard blocks a prompt three times in a row, the session is left out
  of the score and counted separately.
* Each author names a construct they wanted and could not write. **These wishes are a
  main result.** We group them after reading.
* We compare each budget at 100 words with the budget of the reference solution.

## Known before the run

Pilots of `alarm`, `redact` and Own ran with Opus and Haiku and are not counted. All
that ran passed at the first attempt. The first Haiku prompts were blocked by a
safeguard, because our form invited authors to reason in the reply. We removed that
sentence.

The study's designer is the same model as one of the authors. It expects

* Opus and Sonnet to pass at least nine of ten builds within the allowed repairs,
* `redact` and `unpack` to have the loosest budgets, and `distinct` to be easy,
* most swaps to succeed, with failures caused by tight budgets and not by behaviour,
* the most common wishes to be indexed access, early exit from a scan and a loop with a
  computed count.

Own sessions are checked against the author's own examples only. That shows the
plugin does what its author claims. It does not show that the job is useful.

## Run it

```sh
lake build lorenz
cd trials/05-plugins
python3 -B check.py
python3 -B run.py OUTPUT_DIRECTORY
```

It needs Node. A second call with the same directory continues an interrupted run.
