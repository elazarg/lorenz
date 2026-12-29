# How much does a separate policy reader buy?

The [payout example](../../../examples/plugins/payout.lor) takes a batch
and a host policy. The [control](framed.lor) concatenates them and takes
the split as a trusted word. Both process sparse IDs, combine amounts,
honor the first matching cap and publish in first-appearance order.
A [replacement](../../../examples/plugins/summarize-once.lorlib) skips the
rest of a duplicate search at its first earlier match. It accepts the
same public prices as the [original](../../../examples/plugins/summarize.lorlib).
The step ceiling uses the longest input for every occurrence of `n`.

```sh
lake build lorenz
python3 -B experiments/review/readers/check.py
python3 -B tests/plugin_readers.py
```

Compile and certify the three modules once. Then give each 2,059
requests in Node, including full-width words, duplicate caps, malformed
pairs and wrapped totals. Check the replies against Python arithmetic.
For the seven named inputs per module, also check the source bill and
trace against the execution of WABT's listing in the independent meter.

The sample is the [two-payee example](../../../docs/Plugins.md#keep-policy-separate-from-the-batch).
Other rows give the number of payments and policy rows. For 32/1 all
payments go to one payee. For 32/32 each goes to a different payee.

| Payments / policy | Program | Steps reserved | Cells reserved | Steps used | Cells used | Guest ops | Loads |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Sample | Frame | 2,925 | 20 | 727 | 14 | 1,211 | 33 |
| Sample | Separate | 1,369 | 16 | 572 | 14 | 1,083 | 32 |
| Sample | Replacement | 1,369 | 16 | 441 | 14 | 881 | 25 |
| 32/1 | Frame | 111,509 | 132 | 47,053 | 68 | 75,337 | 2,177 |
| 32/1 | Separate | 129,375 | 130 | 38,243 | 68 | 66,757 | 2,176 |
| 32/1 | Replacement | 129,375 | 130 | 3,080 | 68 | 5,191 | 161 |
| 32/32 | Frame | 414,627 | 256 | 58,089 | 192 | 99,703 | 3,169 |
| 32/32 | Separate | 129,375 | 192 | 41,343 | 192 | 83,187 | 3,168 |
| 32/32 | Replacement | 129,375 | 192 | 39,691 | 192 | 86,287 | 3,168 |
| 2/64 | Frame | 440,783 | 264 | 429 | 136 | 733 | 19 |
| 2/64 | Separate | 512,671 | 260 | 333 | 136 | 657 | 18 |
| 2/64 | Replacement | 512,671 | 260 | 316 | 136 | 667 | 18 |

The replacement saves work on repeated IDs. For 32 distinct payments
it takes fewer Lorenz steps yet executes more guest instructions. It
needs control depth eight, up from seven. All three fit one page.

Two limitations matter. First, the price of the two-reader client can
exceed the frame price on unbalanced lengths. A policy of 128 words
makes the batch scan pay as if it also had 128 words. Second, both
providers still group unique payees by rescanning the batch. Reader
lengths alone cannot remove the quadratic cost on distinct IDs.

The contract checks resource compatibility. The oracle checks results
on the generated inputs. An arbitrary provider satisfying the same
resource contract may make a different publication decision.
