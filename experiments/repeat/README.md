# How much does a counted emission cost?

Run `python3 -B experiments/repeat/compare.py` from the checkout root
with a built Lorenz CLI, Node and WABT's `wasm2wat`. An optional final
argument selects another Lorenz executable. The script prints both tables.
Each `baseline` row compiles the same repeat with `--baseline` and
replays the submitted bytes under the same grants.

* **RLE 8** decodes (count, value) pairs. Compare the
  [original](../../examples/plugins/unpack.lor), a [ladder](unpack-ladder.lor)
  that stops testing once the count matches, and the [bounded word
  repeat](../../examples/plugins/unpack-repeat.lor). All reject counts
  outside 1 through 8. All use the original grant for the measured calls.
* **ULEB128** encodes each unsigned 32-bit word in one to five bytes.
  The [literal repeat](../../examples/plugins/varint.lor) stops when the
  remaining value fits in seven bits. The [ladder](varint-unrolled.lor)
  spells out the four possible continuation bytes. For example, 255 gives
  `[255,1]` and 624485 gives `[229,142,38]`.
* **RLE 255** raises the maximum count to 255. The script generates a
  control with eight bit tests and 255 explicit emissions. Both programs
  accept up to 126 input words. The checker proves a width of `128*n`
  for the repeat and reserves `255*n` for the larger control.

Each family uses the componentwise maximum of the listed source steps
and cells, one frame and one credit. The script also checks each program
at its own exact quote and one step or cell short. It compares Node and
the [independent meter](../../tests/plugin_meter.py) with Python references,
including invalid counts, truncation, refusal, no credit, each legal count
and every change of ULEB128 length. Source traces check the three profiles.

Steps, cells and guest instruction caps below use 64 input words. Bytes
and pages describe the certified Wasm. The deployment cap covers every
admitted length up to 3,276 words for RLE 8, 2,730 for ULEB128 and 126
for RLE 255. Host costs are excluded.

Short and long use all minimum or maximum counts, or all zero or maximum
words for ULEB128. Mixed RLE cycles through 1 to 8 or through
`1,2,3,7,8,127,128,255`. Mixed ULEB128 cycles through boundary examples.
The second table distinguishes executed source steps from guest instructions.

## Certified bounds and module size

| Program | Steps | Cells | Bytes | Pages | Guest cap | Deployment cap |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| RLE 8 original | 3,085 | 320 | 462 | 1 | 7,602 | 386,618 |
| RLE 8 ladder | 1,741 | 320 | 462 | 1 | 7,602 | 386,618 |
| RLE 8 repeat baseline | 2,637 | 320 | 331 | 1 | 14,579 | 743,703 |
| RLE 8 repeat | 2,637 | 320 | 319 | 1 | 11,634 | 593,006 |
| ULEB128 ladder | 3,911 | 384 | 408 | 1 | 7,021 | 297,615 |
| ULEB128 repeat baseline | 4,487 | 384 | 319 | 1 | 10,861 | 461,415 |
| ULEB128 repeat compact | 4,487 | 384 | 308 | 1 | 9,837 | 417,735 |
| ULEB128 repeat | 4,487 | 384 | 443 | 1 | 8,109 | 344,025 |
| RLE 255 by bits | 34,957 | 16,384 | 4,921 | 2 | 150,130 | 295,520 |
| RLE 255 repeat baseline | 65,869 | 8,256 | 336 | 1 | 393,971 | 775,581 |
| RLE 255 repeat | 65,869 | 8,256 | 325 | 1 | 296,178 | 583,052 |

## Measured costs on 64 input words

| Program | Steps short | Steps mixed | Steps long | Ops short | Ops mixed | Ops long |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| RLE 8 original | 1,485 | 1,709 | 1,933 | 2,642 | 3,650 | 4,658 |
| RLE 8 ladder | 621 | 953 | 1,261 | 1,874 | 3,314 | 4,658 |
| RLE 8 repeat baseline | 877 | 1,317 | 1,709 | 2,931 | 5,607 | 8,211 |
| RLE 8 repeat | 877 | 1,317 | 1,709 | 2,642 | 4,658 | 6,674 |
| ULEB128 ladder | 583 | 2,101 | 3,911 | 1,901 | 4,196 | 7,021 |
| ULEB128 repeat baseline | 775 | 2,386 | 4,231 | 2,477 | 6,206 | 10,861 |
| ULEB128 repeat compact | 775 | 2,386 | 4,231 | 2,477 | 5,762 | 9,837 |
| ULEB128 repeat | 775 | 2,386 | 4,231 | 2,477 | 4,844 | 8,109 |
| RLE 255 by bits | 1,613 | 5,797 | 17,869 | 2,770 | 21,598 | 75,922 |
| RLE 255 repeat baseline | 877 | 9,237 | 33,325 | 2,931 | 53,127 | 197,907 |
| RLE 255 repeat | 877 | 9,237 | 33,325 | 2,642 | 40,298 | 148,946 |

## Compiler tradeoff

The RLE 8 loop saves source steps over the original and spends more
guest instructions. The reference loop tests a fixed limit and also
decrements the runtime count. An earlier build that simplified only
scalar expressions took 326 bytes and allowed 737,150 operations.
The [countdown proof](../../Lorenz/Plugin/Countdown.lean) justifies
one descending cursor when the compiler can bound the initial count
and check that the body leaves it alone. With the same source quote,
the selected module takes 319 bytes and allows 593,006 operations.
The eight-site ladder still has a lower instruction ceiling.

The solver can [expand](../../Lorenz/Plugin/Unroll.lean) the four literal
visits with their shared early exit. Choosing the default operation goal
over `--min bytes` saves 1,728 guest instructions at the 64-word ceiling
for 135 additional bytes. The measured saving ranges from zero for all
one-byte encodings to 1,728 for all five-byte encodings. Both versions
retain the exact same source grant and work. The hand-written ladder
still has a cheaper source price. Expansion is limited to small, loop-free
bodies. The 255-word control shows why a larger bound deserves a loop.
