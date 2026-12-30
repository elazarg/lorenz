# Compile an owning procedure

The [direct log](../examples/log/direct.lorlib) takes an array, a count
and a sample. It tries to append that many copies of the sample. The
[buffered provider](../examples/log/buffered.lorlib) keeps a temporary
word live during reservation. That one cell can change the result.

Build both from their procedure libraries. These examples run from the
repository root in one shell with Lean and Node installed.

```sh
lake build lorenz
export LORENZ=.lake/build/bin/lorenz
dir=$(mktemp -d)
for provider in direct buffered
do
  "$LORENZ" compile "examples/log/$provider.lorlib" "$dir/$provider.wasm" \
    --owner appendSamples --upto 4096 --pages 1 --lengths 1
done
```

`--upto` bounds the length of the incoming **dense** array. Its capacity
equals its length. The binary takes new arguments at each call.
`--lengths 1` asks for the transport price when the incoming array has
one word. The direct provider quotes 132 steps, 13 cells and one frame.
The buffered provider quotes 144 steps, 13 cells and one frame. Each
requires one `Calls` credit to publish.

## Try the same request on both

```sh
node --input-type=module - "$dir" <<'JS'
import {readFileSync} from 'node:fs'
import {dense, loadOwner} from './tools/owner.mjs'

const grant = {steps: 144, cells: 13, frames: 1, calls: 1}
for (const provider of ['direct', 'buffered']) {
  const append = loadOwner(
    readFileSync(process.argv[2] + '/' + provider + '.wasm'),
    'examples/log/' + provider + '.lorlib',
    {name: 'appendSamples', upto: 4096, length: 1})
  const input = dense([1])
  const reply = append(input, [21, 7, 1, 4, 17], grant)
  console.log(provider, reply.offer.tag, reply.owner.read(), reply.owner.capacity)
}
JS
```

The request gives the procedure **21 steps, 7 total cells and 1 frame**.
The last two words ask for four copies of 17. Both calls publish and the
host accepts both results.

| Provider | Procedure cells granted | Result | Capacity | Step peak | Cell peak |
|---|---:|---|---:|---:|---:|
| Direct | 7 | left `[1,17,17,17,17]` | 5 | 18 | 7 |
| Buffered | 7 | right `[1]` | 1 | 15 | 3 |
| Buffered | 8 | left `[1,17,17,17,17]` | 5 | 21 | 8 |

The old allocation stays live during growth. A failed reservation is a
branch in the procedure. The resulting owner depends on what that
branch does. In [`appendPair`](../experiments/review/owners/cases.lorlib)
the first append can succeed and the second can fail. A right result
then includes the first new word. In `preallocate` cancellation can leave
extra capacity even though no words were appended.

### Keep the three measures separate

1. The **procedure** grant in the request includes staging at `n+3` steps,
   `n+1` cells and zero frames, then the typed call with dispatch. Each
   gate records a peak and a refund. Their difference gives the net cost,
   including cells still live in the returned owner.
2. The **transport** grant pays to execute the plugin that computes the
   decision and receipt. Omit the third argument to use `append.quote.source`.
   The plugin can report a procedure denial even when fully funded.
3. The **guest** bill bounds Wasm execution and deployment. For example,
   the direct build above fits one page and at most 297 guest operations.
   These units exclude the cost of the host callback and JS storage.

`loadOwner` checks the exact bytes against the source and binds the input
length. Use a different checked instance for another length. A synchronous
fourth argument `offer => boolean` can accept or refuse publication.
The default accepts.

| Status | Meaning | Credits spent | Handle after return |
|---:|---|---:|---|
| 0 | Transport denied | 0 | Original |
| 1 | Procedure grant denied | 0 | Original |
| 2 | No publication credit | 0 | Original |
| 3 | Host refused the offer | 1 | Original |
| 4 | Host accepted the offer | 1 | `reply.owner` |

A throwing callback raises `PublicationError` with a charged `.receipt`.
`reply.offer` contains a tag, suffix, capacity and usage when publication
was attempted. Only acceptance moves the input handle. `read()` gives a
copy. Use `reply.owner.compact()` to consume the result and make a new dense
handle for another call. This discards spare capacity and the new call pays
staging again. Independent arrays held by JavaScript remain independent.

## Inspect the wire

```sh
src=examples/log/direct.lorlib
"$LORENZ" certify "$src" "$dir/direct.wasm" --owner appendSamples \
  --upto 4096 --lengths 1 --quote-json
node tools/plugin.mjs "$dir/direct.wasm" 1 144 13 1 1 21 7 1 4 17 \
  --certify "$src" --owner appendSamples --upto 4096
```

A checked `append-v1` call leaves the initialized prefix with the host.
The guest receives its length, the four transport allowances, then the
logical grant and scalar arguments. Its offer has eight header words
followed by the initialized suffix.

```text
tag capacity stepPeak stepRefund cellPeak cellRefund framePeak frameRefund
  1        5       18          0        7          1         1           1   17 17 17 17
```

Tags 0, 1 and 2 denote a plain array, left and right. The host combines
the saved prefix with exactly that suffix. The input region remains
reserved in the Wasm layout and the transport price includes its cells.
The [deployment theorem](../Lorenz/Owner/Deployment.lean) permits arbitrary
initial guest memory. It establishes the result and cost bounds without
assuming the input words were copied there.

## Compiler boundary

`--owner` selects an exported procedure with one leading array, zero
or more word parameters and one array or `(array | array)` result.
The [source witness](../Lorenz/Owner/Witness.lean) follows the actual
typed operations, including supported nested procedure calls. The
[generator](../Lorenz/Owner/Export.lean) checks that the prefix survives
and the additions, receipt and output bounds fit. It rejects unhandled
operations such as array edits, scans and loops. The
[owning frame encoder](../experiments/review/owners/README.md) still uses
a separately proved implementation. Symbolic expansion and expanded
script size have independent limits of 32,768 visits and nodes.

The [sharing pass](../Lorenz/Owner/Share.lean) proposes local bindings,
substitutes their definitions back and checks equality. It [keeps the
change](../Lorenz/Owner/Optimize.lean) only when every original transport
grant still suffices. With `--upto 4096` the tradeoff is measurable.

| Procedure | Transport steps before → after | Guest operations | Bytes | Locals |
|---|---:|---:|---:|---:|
| Direct log | 234 → 132 | 825 → 297 | 2,988 → 1,404 | 15 → 23 |
| Buffered log | 257 → 144 | 979 → 309 | 3,672 → 1,469 | 15 → 24 |
| Preallocate | 159 → 79 | 478 → 170 | 1,343 → 671 | 10 → 14 |
| Append pair | 782 → 182 | 13,735 → 345 | 28,504 → 1,672 | 14 → 26 |

The ordinary [plugin search](Compiler.md) then applies machine caps
and ranks checked builds. `--baseline` selects a Wasm lowering of the
already optimized script.

To compare procedure execution, independent Wasm execution and host
behavior, run the following with Node and WABT installed.

```sh
python3 -B tests/owner_compile.py
python3 -B tests/owner_host.py
```
