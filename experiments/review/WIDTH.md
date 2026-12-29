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
| Saved capacity on one word at `139cc3b` | 4/12 | 4/12 | 2/2 | 310 | 31,070 |
| Also track the first four visits | 12/12 | 9/12 | 2/2 | 713 | 71,461 |

The [first checker](../../Lorenz/Stream/Potential.lean) finds a table on
a state variable. For example a decoder can emit eight copies on its
second visit after saving four slots from the first. Check the peak
before rollback as well as the resulting length. This proof applies to
arbitrary input lengths and values. The compiler can miss a proof.

[Tracking the prefix](../../Lorenz/Stream/Prefix.lean) covers a
different pattern. Some authors hold the first three bytes in three
distinct registers with individual empty markers. The first three
visits cannot write anything. The fourth can write one byte, and the
final flush can write at most three. Propagating the initial register
values through the first four iterations proves the bound at short
lengths and pays for the flush on longer inputs. A structural estimate
applies to the unbounded remainder. Three decoders store a checked
input word as the pending count. The finite table search loses that
range when assigning the input. Those widths remain unproved here.

Every provider accepted at the narrower width must replace the original
provider without changing the old client's admission gates. Only after
that check do we ask for the smaller width in the client. At 100 words
the new cell quotes are 200 and 500 respectively. Three redactors,
including the control, fall from two pages to one. Six trial decoders already
delaying part of their output each save four cells. The other three
accepted trial decoders save 400 each. The step gates are unchanged.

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
