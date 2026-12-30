# Replace a plugin provider

Check compatibility, then decide whether the new provider must also
preserve [behavior on every input](#require-identical-behavior-on-every-input).
Use the [framed message](Plugins.md#try-a-framed-message) as the first client.
Its [fixed price](Plugins.md#set-a-portable-price) lets two different decoders
share a grant. If a supplier publishes a larger bound, [try `--fit`](Fit.md)
to prove the old promise directly from the new implementation.

Run the blocks in order from the root of the [download or checkout](../README.md).
Keep one shell open and use Node.js for host commands. Proofs, tests and
measurements are in the source checkout. See [plugin basics](Plugins.md)
for grants and [status codes](Plugins.md#read-the-receipt).

```sh
if [ -f ./lorenz ]; then
  l=./lorenz
else
  l=.lake/build/bin/lorenz
  [ -x "$l" ] || lake build lorenz
fi
dir=$(mktemp -d)
src=examples/plugins/receive.lor
old=examples/plugins/decode-frame.lorlib
new=examples/plugins/decode-frame-fast.lorlib
"$l" compile "$src" "$dir/read.wasm" --pages 1 --ops 135215
node tools/plugin.mjs "$dir/read.wasm" 42,0,0,7,0,1 59 12 1 1
```

## Change the provider without editing the client

```sh
"$l" check "$new" --against "$old"
"$l" relink "$src" "$old" "$new" --same
"$l" compile "$src" "$dir/other.wasm" --replace "$old" "$new" --same
"$l" certify "$src" "$dir/other.wasm" --replace "$old" "$new" --same
node tools/plugin.mjs "$dir/other.wasm" 42,0,0,7,0,1 59 12 1 1
```

Both binaries deny at 58 steps and accept at 59. Without the client's
fixed budget, the replacement's `7*n+7` pass would already allow
a call at 53 steps. Resource compatibility preserves admission.
It need not preserve denial, validation or the payload. Here `--same`
proves matching gates and offers. The [framing proof](../Proofs/Frames.lean)
also establishes what both decoders compute, including on invalid inputs.

For a given input and arguments there is an exact test at the source
level. Run both providers with one credit and an accepting host at the
original client's quote. Repeat at the replacement's quote if it differs.
If status and attempted payload match in both comparisons, they match at
**every** source budget, credit count and host reply for this input.
[The proof](../Lorenz/Plugin/Publication.lean) uses the fact that the
probe distinguishes budget denial, invalid input and every valid payload,
including an empty one. It covers neither other inputs nor scratch contents.
Use a simulated host for the probes. Quotes outside the i32 range require
the source model.

| Decoder | Bytes | Worst ops up to 4,096 words | Ops on the six-word sample | Peak control depth |
| --- | ---: | ---: | ---: | ---: |
| Original | 307 | 135,215 | 203 | 5 |
| Replacement | 307 | 127,023 | 215 | 5 |

The second decoder tests for an escape first. It saves a comparison
on the longest path and adds one on ordinary nonzero words. Recheck
target caps on every replacement.

The [two fixed modules](../Proofs/ReceiveBytes.lean) are checked by
Lean's kernel against the client and each provider text. The
[receive proof](../Proofs/Receive.lean) covers both for every wire,
allowance, quota and host response. A call carrying `payload` occurs
if and only if the request is funded, a credit is available and the
wire is exactly `frame payload`. Even when earlier scratch contents
differ, the two modules agree on status and attempted payload.
`Replay.bounded` applies the machine limits in the table to every path.
In a source checkout, run `lake build Proofs.Receive` to check the proof and
`lake env lean --run tests/Plugin.lean` to compare fresh compiler output
with the checked bytes.

## Require identical behavior on every input

Use `relink CLIENT OLD NEW --same` when the client needs both admission
and publication to stay the same. For example, commute both sums in
the [codec library](../lib/codec.lorlib) and rename its state variable.
Compile, certify and run the original two-stage client.

```sh
both=examples/plugins/delta-roundtrip.lor
codec=lib/codec.lorlib
other="$dir/reordered.lorlib"
sed -e 's/previous + sample/sample + previous/' \
    -e 's/previous + delta/delta + previous/' \
    -e 's/previous/last/g' "$codec" > "$other"
"$l" relink "$both" "$codec" "$other" --same
"$l" compile "$both" "$dir/same.wasm" --replace "$codec" "$other" --same
"$l" certify "$both" "$dir/same.wasm" --replace "$codec" "$other" --same
LORENZ="$l" node tools/plugin.mjs "$dir/same.wasm" 1,8,4 72 9 1 1 2 2 \
  --certify "$both" --replace "$codec" "$other" --same
```

Expect `[1,8,4]` and one credit spent. One `--same` requires a proof
for **each** `--replace`, in order. It compares admission in both
directions. A cheaper provider may need the client to pin its original
budget. The [agreement proof](../Lorenz/Plugin/Agreement.lean) then
covers every input of the declared arity, budget, credit count and host
reply. A denial, an invalid result and an offer of an empty list remain
distinct. [Separate compilation](../Lorenz/Plugin/Substitution.lean)
preserves status and attempted payload. Each build has its own guest
costs, scratch contents and target limits.

The [comparison](../Lorenz/Stream/Correspondence.lean) handles a
single forward scan over one reader, with register initialization,
assignments, word tests, and **zero or one** emission per visit.
A visit can change state after emitting. The [visit proof](../Lorenz/Stream/Event.lean)
distinguishes an absent output from an emitted zero. The word solver
checks initial register values, then compares the optional output and
next state on a shared input. Induction extends the result to the
whole array. The final validity tests must agree in related states.

Corresponding registers follow the parameter and initialization order.
Temporaries must be assigned before use on all paths. The initial
comparison allows 32,768 block and expression nodes per side. The
symbolic check tracks up to 64 carried words including the reader length.
A stage with nested loops, indexed reads, multiple emissions or several
readers can also pass by [direct comparison](../Lorenz/Stream/Identity.lean).
The checker pairs corresponding names, including reader lengths, parameters
and loop variables, then compares their uses throughout the stage.
[These tests](../tests/plugin_rename.py) exchange the names of two readers,
preserving each use. Changing which reader supplies a length fails.
Most slots need a consistent partner throughout the stage. The
[loop check](../Lorenz/Stream/LocalScan.lean) also lets two ordinary
`for x in reader` loops reuse `x` where a supplier uses two names.
Each visit must overwrite the private slot before the body reads it.
A later read outside the loop can observe an older value after an
empty scan. The proof keeps that case separate.

The checker can also recognize these changes in a supplier.

- One implementation sets a private flag to one on a match and tests
  for zero. Another clears a permission flag and tests for nonzero.
  [The flag proof](../Lorenz/Stream/Polarity.lean) checks initialization
  through branches and exits. Emitting the changed value would fail.
- The [range check](../Lorenz/Stream/RangeChecks.lean) compares unsigned
  bounds in a guard. `(x | y) > 65535` and `(x > 65535) | (y > 65535)`
  agree because 65535 has all sixteen low bits set. A limit of 6 fails
  this test. With `x = 4` and `y = 3`, only their bitwise OR exceeds 6.
- A final `finish out valid` can discard private words just before
  `return valid`. [The offer proof](../Lorenz/Plugin/Observable.lean)
  requires the client to reject a zero result. An override such as
  `accept 1` could expose the discarded words. A raw stream comparison
  still observes the output even on failure.
- One supplier can validate an input, then process it in a second
  loop guarded by the validity flag. Another can do both in one loop.
  [The checker](../Lorenz/Stream/Fusion/Proposal.lean) pairs visits over
  the same words or records, checks that processing cannot change a
  later validation decision and requires the client to reject a zero
  result. A bad later record can then hide different private output.
  In the [warehouse example](Fit.md) this check proves the same offers
  while preserving the supplier's actual loop structure and price.

A branch can test a single flag with `if flags & 2` or
`if (flags & 2) == 2`. The [one-bit lemma](../Lorenz/BitTest.lean)
lets `--same` compare these conditions. It also lets the Wasm compiler
omit the equality. The source budget still pays for the written test.
In an emitted word the two expressions can produce 2 and 1 respectively.
For a mask of 3, the conditions differ when just one flag is set.
The [tests](../tests/plugin_bit_conditions.py) cover all 32 bit positions.

For [read-only array calls](PluginQueries.md#call-a-read-only-array-function), the
[comparison](../Lorenz/Loan/Alpha.lean) follows the resolved functions
and any nested calls. Private bindings can change names if each use
still refers to the corresponding binding. The caller must use the same
reader and destination. All the array calls in one stage share 32,768
checks, including lookups through earlier bindings. The [tests](../tests/plugin_queries.py)
accept a renamed search library and reject changing `<` to `<=`, even
though both searches have the same price.

Unsupported shapes, exhausted analysis limits and unproved
equalities all stop `--same`. Failure alone does not show that the
providers disagree.

In a [trial with eight new implementations](../experiments/review/suppliers/RESULTS.md)
of a payment policy, all eight fit the old price and passed the reference
tests. The checker proved the offers of only two. Both used the same
rescan as the reference. A table update, a bit set and a cached first
key all gave it different computations to compare. Treat behavior as
an additional guarantee only when the check succeeds.

For example, swap just the decoder in the
[framed payout](PluginPipelines.md#pass-a-decoded-batch-directly-to-a-validator).
The payout stage still reads the same independently supplied policy.

```sh
"$l" relink examples/plugins/framed-payout.lor "$old" "$new" --same
```

For a concrete failure, replace `set previous = delta;` in the decoder
with `set previous = previous;`. Every empty and one-word test still
agrees. [The regression](../tests/plugin_same.py) finds 1,296 different
results in 1,364 short round trips. Both providers have the same price.
The checker cannot establish equal state for the next visit.
