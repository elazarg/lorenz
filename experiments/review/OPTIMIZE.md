# Can a different build meet the same host budget?

The client fixes admission and the provider fixes the algorithm. Vary
only the WebAssembly implementation. Check the resulting bytes at the
requested limits. A low measured count on a sample alone cannot justify
an acceptance.

```sh
lake build lorenz
python3 -B tests/plugin_search.py
python3 -B tests/plugin_readers.py
```

## Reference and selected builds

Each row gives the **ceiling** on guest operations over permitted reader
lengths and the actual file size. `--baseline` selects the reference.
The public source grants and the import are identical in each pair.

| Client | Reference ops | Selected ops | Reference bytes | Selected bytes |
| --- | ---: | ---: | ---: | ---: |
| bursts | 868,415 | 802,878 | 462 | 438 |
| csv-column | 786,440 | 753,674 | 639 | 626 |
| distinct | 1,452,339 | 1,452,339 | 315 | 315 |
| gather | 135,227 | 135,226 | 291 | 289 |
| paths | 434,229 | 401,460 | 345 | 326 |
| payout-lengths | 14,716,507 | 14,715,993 | 591 | 583 |
| payout-lengths replacement | 15,765,079 | 14,715,989 | 605 | 591 |
| payout | 14,716,499 | 14,715,985 | 579 | 571 |
| payout replacement | 15,765,071 | 14,715,981 | 593 | 579 |
| readings | 135,215 | 135,215 | 265 | 265 |
| receive | 151,599 | 135,215 | 321 | 312 |
| receive replacement | 143,407 | 127,023 | 321 | 312 |
| unpack | 393,171 | 386,618 | 467 | 462 |

The scalar pass folds constants, removes identities and changes which
arm tests for zero. The [proof](../../Lorenz/Plugin/Optimize.lean)
preserves evaluation on every initial state. This includes the difference
between a skipped arm of an `if` and an evaluated operand of `select`.
[Search](../../Lorenz/Plugin/Search.lean) uses the bill for each candidate
after checking the bytes. These measurements cover this set of examples.
They give no guarantee that any pass will improve every program.

## A provider decision reverses

For [payout-lengths](../../examples/plugins/payout-lengths.lor) at four
batch words and 128 policy words, the gates always require 5,635 steps
and 136 cells. The following are certified guest instruction ceilings
for all contents at those lengths.

| Provider | Reference | Selected |
| --- | ---: | ---: |
| Original | 12,183 | 12,177 |
| Replacement | 13,235 | 12,173 |

For a 13,000-operation grant, only the original reference build fits.
Both selected builds fit. Tighten the grant to 12,175 and only the
selected replacement fits. This does not promise that any particular
request executes that many instructions.

```sh
l=.lake/build/bin/lorenz
p=examples/plugins
"$l" target "$p/payout-lengths.lor" --lengths 4,128 --request-ops 12175 \
  --replace "$p/summarize.lorlib" "$p/summarize-once.lorlib"
```

The [host check](../../tests/plugin_readers.py) writes an output file
only after checking the actual bytes and input lengths. [Talos and
WABT](../compiler/talos/README.md) replay both builds of the frame,
payout and lookup workloads. Those replays test the correspondence
between the model and engines. The certificate only bounds guest work.
