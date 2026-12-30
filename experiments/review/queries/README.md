# How much does a reusable range query cost?

The [plugin](../../../examples/plugins/ranges.lor) calls
[closed_interval_count](../../../lib/search.lorlib) once per pair of
inclusive endpoints. The [manual search](ranges-manual.lor) writes both
binary searches in the stream. The [scan](ranges-scan.lor) restarts at
the first timestamp and stops above the upper endpoint. All three check
sortedness once, return zero for a reversed interval and withhold the
batch if timestamps decrease or an endpoint is missing.

Run `python3 -B experiments/review/queries/check.py` from the repository
root with a built compiler and Node. Use `--lorenz PATH` for another
build. The script compiles and certifies each module once before generating
inputs. Each gets the same ten cases, including seeded random words.
Node checks all results against direct Python counts and checks denials
one step or cell short. Each module handles 29 calls on one instance.

Let `n` be timestamp count and `p` the shorter endpoint count. All use
one page and reserve the three input lengths plus `p` cells. The prices
include four steps for plugin dispatch, test, split and publication.

| Implementation | Source steps reserved | Wasm bytes |
| --- | ---: | ---: |
| Library | `10*n + p*(8*bits(n) + 36) + 16` | 1,084 |
| Manual | `10*n + 623*p + 16` | 612 |
| Scan | `10*n + p*(14*n + 7) + 14` | 483 |

The library charges its published `8*bits(n) + 29` per call even when
a search finishes early. Two argument reads, one call dispatch, two
reader advances and the emission add seven. For at least one pair,
the library beats the scan's step price starting at four timestamps.

| Case | Program | Source used / price | Guest ops / ceiling |
| --- | --- | ---: | ---: |
| 1 timestamp, 4,096 pairs | Library | 180,247 / 180,250 | 688,344 / 4,493,460 |
| | Manual | 319,579 / 2,551,834 | 590,010 / 4,198,518 |
| | Scan | 59,343 / 86,040 | 212,042 / 262,270 |
| 4,096 timestamps, 4 pairs | Library | 29,248 / 41,536 | 86,062 / 86,436 |
| | Manual | 30,846 / 43,468 | 85,760 / 86,118 |
| | Scan | 117,543 / 270,378 | 280,288 / 508,162 |
| 4,096 timestamps, 4,096 pairs | Library | 602,128 / 614,416 | 4,198,156 / 4,575,360 |
| | Manual | 2,244,162 / 2,592,784 | 3,919,588 / 4,280,418 |
| | Scan | — / 234,950,670 | — / 436,445,290 |

On the full page the library wins on source steps. Manual search takes
fewer guest operations and has a tighter ceiling. The manual program
hardcodes 13 rounds for the 4,096-word limit. The [compiler](../../../Lorenz/Plugin/Seek.lean)
derives the same limit from the table reservation, using four locals
for each partition and computing the midpoint without overflow.

The reference library build (`--baseline`) allows 32 rounds. On the
full page it uses 4,198,181 guest operations under a 10,645,632 ceiling.
The selected build changes two loop bounds. Most searches already
stopped early, so the main improvement is the smaller deployment grant.
On one timestamp with 4,096 pairs the source price adjusts to one
round, while the guest ceiling still reserves 13.

Values also matter. On timestamps 1 through 128, 128 copies of `[0,0]`
cost the scan 8,810 guest operations against 90,368 for the library.
Changing only the upper endpoints to the largest word raises the scan
to 433,514 and leaves the library at 87,424. Neither quote changes.

Counts come from `lorenz trace --wasm` and exclude host work. With WABT
installed the [independent meter](../../../tests/plugin_meter.py) also
checks traces up to 500,000 operations. The full scan runs in Node only.
