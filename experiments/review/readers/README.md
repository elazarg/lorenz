# How much does a separate policy reader buy?

The [payout example](../../../examples/plugins/payout.lor) takes a batch
and a host policy. The [control](framed.lor) concatenates them and takes
the split as a trusted word. Both process sparse IDs, combine amounts,
honor the first matching cap and publish in first-appearance order.
A [replacement](../../../examples/plugins/summarize-once.lorlib) stops
a duplicate search at the first earlier match. Its public work price saves `2*b*p + 4` steps against the
[original](../../../examples/plugins/summarize.lorlib).

We tested two clients with each separate-reader provider. The first sets
a price in the maximum length `n`. The [second](../../../examples/plugins/payout-lengths.lor)
fixes the original provider's price in batch words `b` and policy words `p`.
Both clients keep identical gates across this swap.

| Client | Steps reserved | Cells reserved |
| --- | --- | --- |
| Frame | `25*(b+p)² + 39*(b+p) + 35` | `2*(b+p)` |
| Uniform | `31*n² + 37*n + 31` | `b+p+n` |
| By length | `21*b² + 10*b*p + 37*b + 31` | `2*b+p` |

At equal lengths the two separate-reader gates agree. Since `b ≤ n` and
`p ≤ n`, using actual lengths never increases either charge. The
[replacement proof](../../../Lorenz/Replace.lean) checks the products
by argument position, so exchanging `b²` and `p²` can fail even though
both reduce to `n²`.

```sh
lake build lorenz
python3 -B experiments/review/readers/check.py
python3 -B tests/plugin_readers.py
```

The comparison uses `--baseline` and `trace --wasm` to keep the same
instruction stream as the original experiment. See [target selection](../OPTIMIZE.md)
for the optimized builds and the change in which providers fit a cap.

Compile and certify all five modules once. Then give each 2,059
requests in Node, including full-width words, duplicate caps, malformed
pairs and wrapped totals. Check the replies against Python arithmetic.
For the seven named inputs per module, also check the source bill and
trace against execution of WABT's listing in the independent meter.

## What is reserved?

The sample is the [two-payee example](../../../docs/PluginPipelines.md#keep-policy-separate-from-the-batch).
Other rows give the number of payments and policy rows. For 32/1 all
payments go to one payee. For 32/32 each goes to a different payee.
Each cell of the table gives **steps / cells**.

| Payments / policy | Frame | Uniform | By length |
| --- | ---: | ---: | ---: |
| Sample | 2,925 / 20 | 1,369 / 16 | 1,249 / 16 |
| 2/64 | 440,783 / 264 | 512,671 / 260 | 5,635 / 136 |
| 32/1 | 111,509 / 132 | 129,375 / 130 | 89,695 / 130 |
| 32/32 | 414,627 / 256 | 129,375 / 192 | 129,375 / 192 |

## What can the host certify before reading the contents?

With `certify --lengths` the host can check an instruction allowance
against the actual lengths. The same module covers every row. The table
gives guest instruction **ceilings** for the two by-length builds.

| Payments / policy | Original | Replacement |
| --- | ---: | ---: |
| Sample | 2,269 | 2,385 |
| 2/64 | 12,183 | 13,235 |
| 32/1 | 146,715 | 155,159 |
| 32/32 | 234,011 | 250,391 |

At 2/64 the original passes `--lengths 4,128 --request-ops 13000`.
The replacement fails that check despite having the same source gate.
The count depends on the bytes and lengths. A low instruction count
on some data is insufficient to certify the whole row.

## What runs?

The separate-reader columns below use actual lengths at admission.
Switching from the uniform gate adds eight guest instructions in these
runs and twelve bytes to each module. The two gates agree on actual
source work, peak borrowed cells, loads and stores for each funded run.

| Payments / policy | Program | Steps used | Cells used | Guest ops | Loads |
| --- | --- | ---: | ---: | ---: | ---: |
| Sample | Frame | 727 | 14 | 1,211 | 33 |
| Sample | Original | 572 | 14 | 1,091 | 32 |
| Sample | Replacement | 425 | 14 | 903 | 25 |
| 2/64 | Frame | 429 | 136 | 733 | 19 |
| 2/64 | Original | 333 | 136 | 665 | 18 |
| 2/64 | Replacement | 306 | 136 | 683 | 18 |
| 32/1 | Frame | 47,053 | 68 | 75,337 | 2,177 |
| 32/1 | Original | 38,243 | 68 | 66,765 | 2,176 |
| 32/1 | Replacement | 3,017 | 68 | 5,517 | 161 |
| 32/32 | Frame | 58,089 | 192 | 99,703 | 3,169 |
| 32/32 | Original | 41,343 | 192 | 83,195 | 3,168 |
| 32/32 | Replacement | 35,691 | 192 | 82,583 | 3,168 |

The replacement saves work on repeated IDs. For two payments and
64 policy rows it takes fewer Lorenz steps yet executes more guest
instructions. It needs control depth eight, up from seven. At the
512-word limit its target ceiling is 15,765,079 operations versus
14,716,507 for the original. All five modules fit one page.

Both providers still group unique payees by rescanning the batch.
Reader lengths alone cannot remove the quadratic cost on distinct IDs.
The contract checks resource compatibility. The oracle checks results
on the generated inputs. An arbitrary provider satisfying the same
resource contract may make a different publication decision.
