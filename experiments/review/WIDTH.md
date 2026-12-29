# Can providers prove their actual output width?

The [plugin trial](../../trials/05-plugins/RESULTS.md) has 12 final
redactors and 12 final run-length decoders including replacements.
Retain the source, work quote and limit of each submission. Change
only the requested width to `n` for redaction and `4*n` for decoding.
The two reference providers are separate controls. The original
trial scores are unchanged.

| Analysis | Redact | Unpack | Controls | Source traces | Wasm calls |
| --- | ---: | ---: | ---: | ---: | ---: |
| Structural at `d314876` | 0/12 | 0/12 | 0/2 | 0 | 0 |
| Saved capacity on one word | 4/12 | 4/12 | 2/2 | 310 | 31,070 |

The [first checker](../../Lorenz/Stream/Potential.lean) finds a table on
a state variable. For example a decoder can emit eight copies on its
second visit after saving four slots from the first. Check the peak
before rollback as well as the resulting length. This proof applies to
arbitrary input lengths and values. The compiler can miss a proof.

Every provider accepted at the narrower width must replace the original
provider without changing the old client's admission gates. Only after
that check do we ask for the smaller width in the client. At 100 words
the new cell quotes are 200 and 500 respectively. Three redactors,
including the control, fall from two pages to one. A decoder already
delaying part of its output saves only four cells. The others tested
at this stage save 400. The step gates are unchanged.

Compile and certify each accepted program. Replay the original seeded
sets in Node, then compare the source and Node on edge cases including
a full buffer, invalid inputs, short budgets and zero call credits.
The maximum length cases reach the new cell ceiling. The replay uses
the frozen trial's Python oracles. It checks the implementation on
these inputs and does not certify functional equivalence in general.

```sh
lake build lorenz
python3 -B experiments/review/widths.py
python3 -B tests/plugin_width.py
```

To compare the same sources with a previous build, pass
`--baseline PATH_TO_OLD_LORENZ` to `widths.py`.
