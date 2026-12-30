# Offer one report to a backup

The [alarm plugin](../examples/plugins/alarm-fallback.lor) builds one
packet. The guest offers it to `primary`. Only an explicit refusal
allows a second attempt, and each attempt needs one `Calls` credit.

```v
use "alarms.lorlib";

plugin alarms upto (16128) width <= arg(1)
  publish to primary else backup with quota(Calls);
```

Run both blocks from the [download or checkout](../README.md) in one
shell. The readings 104 and 99 reach the threshold 80. Their positions
fit in a [four-word packet](PluginWidth.md), so the offer is `[0,1,3]`.

```sh
if [ -x ./lorenz ]; then
  export LORENZ=./lorenz
else
  lake build lorenz
  export LORENZ=.lake/build/bin/lorenz
fi
src=examples/plugins/alarm-fallback.lor
wasm=$(mktemp -d)/alarm.wasm
"$LORENZ" compile "$src" "$wasm" --pages 1 --lengths 4 --words 80,4
for credits in 0 1 2; do
  "$LORENZ" trace "$src" --wasm "$wasm" 24,104,17,99 3992 8 1 "$credits" 80 4 --decline primary
done
```

| Replies | Credits | Status | Spent | Guest ops |
|---|---:|---:|---:|---:|
| No attempts | 0 | 2 | 0 | 425 |
| Primary refuses | 1 | 2 | 1 | 433 |
| Primary refuses, backup accepts | 2 | 4 | 2 | 437 |
| Both refuse (`--refuse`) | 2 | 3 | 2 | 437 |
| Primary accepts | 2 | 4 | 1 | 429 |

Status 2 can follow a refusal. Check `attempts` before deciding whether
a host saw the report. Status 0 (budget denial) and 1 (invalid input)
leave the publication list empty. If a [lookup](PluginLookup.md) precedes
validation, status 1 can still carry a query log and charge credits.

## Register the callbacks

```sh
node --input-type=module - "$src" "$wasm" <<'JS'
import {readFileSync} from 'node:fs'
import {loadCertified} from './tools/plugin.mjs'

const run = loadCertified(readFileSync(process.argv[3]), process.argv[2],
  [4], ['--words', '80,4', '--pages', '1'])
const saved = []
const receipt = run([24,104,17,99], [3992,8,1,2,80,4], {
  primary() { return false },
  backup(packet) { saved.push(packet); return true }
})
console.log(saved, receipt.attempts, receipt.remaining)
JS
```

Supply one synchronous function per name. The guest imports them in
source order. Each receives an independent copy. A thrown exception
or a non-Boolean reply spends the credit and stops execution. Catch
[`PublicationError`](PluginHost.md#handle-callback-failures) to inspect
the interrupted attempt. A callback can have an external effect even
when it refuses. Use fallback only where another attempt is appropriate.

## Price and check the route

Use up to 16 distinct names. The default `publish with quota(Calls);`
keeps its single callback. Named destinations work with word and
[packed](PluginFiles.md#pack-input-and-output-bytes) storage and at
the end of a [pipeline](PluginPipelines.md). The checker binds import
names, call order and credit checks to the source. The host is
responsible for connecting each name to the intended service.

Each additional destination reserves two Lorenz steps, one credit
and eight guest operations. A credit is spent only on a call. Scratch
and the number of passes stay the same. The maximum alarm input still
fits one page. The [proof](../Proofs/AlarmFallback.lean) checks this
module against the same [alarm stream](../examples/plugins/alarms.lorlib)
as the single-destination example.
