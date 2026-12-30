# Host a certified plugin

Check submitted bytes before instantiation, [read a quote](#read-a-quote)
and [reserve enough work for a queue](#serve-a-queue). The
[payout example](PluginPipelines.md#keep-policy-separate-from-the-batch)
takes a batch, a policy and an expected total. The host can accept
or refuse the resulting report.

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
export LORENZ="$l"
p=examples/plugins
```

## Check the guest budget for one request

The source price controls admission. A host can also require a limit on
the **Wasm instructions** the guest can execute. Use the same certified
module for every request, and pass lengths in reader order.

```sh
client="$p/payout-lengths.lor"
"$l" compile "$client" "$dir/by-length.wasm" --pages 1
"$l" certify "$client" "$dir/by-length.wasm" --lengths 4,128 --request-ops 13000
"$l" target "$client" --lengths 128,4
"$l" target "$client" --lengths 4,128 \
  --replace "$p/summarize.lorlib" "$p/summarize-once.lorlib"
```

The first check succeeds with `guest_ops<=12177`. Swapping the lengths
raises the ceiling to 577,369. The replacement needs a ceiling of 12,173
at the original lengths. At a limit of 12,175 the host can certify only
the replacement despite identical source gates. The [comparison](../experiments/review/OPTIMIZE.md)
also shows why the reference builds give a different answer. A failed
check means the bound is too high to certify. Many paths cost less.

`--ops` still limits the whole deployment (14,715,993 for this client).
`--request-ops` checks a bound for the given lengths. The compiler can
use it to select a fitting implementation. `certify` always checks the
exact submitted bytes. There is no extra runtime gate. Match the actual
lengths and binary to the ones certified. Both counts exclude the cost
of the host callback.

See [build selection](PluginCompiler.md#minimize-the-cost-of-one-request)
to compare instruction ceilings before choosing the bytes.

## Bind a module to input lengths

The sample host can bind the certificate to a private copy of the module
and the actual lengths before instantiation. Pass `--certify` and the
trusted source after the usual arguments. Put all compiler caps and
any `--replace OLD NEW` after that. For this six-word by four-word
request the ceiling is 2,261.

```sh
LORENZ="$l" node tools/plugin.mjs "$dir/by-length.wasm" 501,2500,733,1200,501,700 \
  --reader 501,3200,733,1200 1249 16 1 1 4400 \
  --certify "$client" --pages 1 --request-ops 2261
```

Lower the last number to 2,260 and the host refuses to load the module.
A certification error occurs before any guest status or call. The host
uses the `lorenz` executable on `PATH` unless `LORENZ` points to another
copy. The command `lorenz certify SOURCE -` reads the submitted bytes
from standard input, so the engine consumes the same bytes checked by
the compiler even if the file is replaced.

For repeated calls from JavaScript, use a trusted source path and bind
the lengths once. The returned function checks the lengths on each call,
before accessing the elements. Other data of the same lengths are fine.

```sh
node --input-type=module - "$dir/by-length.wasm" <<'JS'
import {readFileSync} from 'node:fs'
import {loadCertified} from './tools/plugin.mjs'

const bytes = readFileSync(process.argv[2])
const publish = words => words.length <= 6
const run = loadCertified(bytes, 'examples/plugins/payout-lengths.lor',
  [6, 4], ['--pages', '1', '--request-ops', '2261'])
const {source, guest} = run.quote
const reply = run([[501,2500,733,1200,501,700], [501,3200,733,1200]],
  [source.steps, source.cells, source.frames, source.calls, 4400], publish)
console.log(guest.ops, reply)
JS
```

This host accepts up to six output words. Expect a ceiling of 2,261
and an accepted report of `[501,3200,733,1200]`.

## Install once for a range of lengths

With one reader, you can certify an entire interval at installation.
Then bind any length from 0 through the chosen maximum without starting
the checker. Each binding has its own memory and callbacks.

```sh
decoder=examples/plugins/unvarint.lor
"$l" compile "$decoder" "$dir/decoder.wasm" --byte-input
node --input-type=module - "$dir/decoder.wasm" "$decoder" <<'JS'
import {readFileSync} from 'node:fs'
import {installCertified} from './tools/plugin.mjs'

const at = installCertified(readFileSync(process.argv[2]), process.argv[3],
  13104, ['--byte-input', '--pages', '1'])
const {steps, cells, frames, calls} = at.price(3).source
const run = at(3)
console.log(at.guest.ops, run.quote.guest.ops,
  run([229,142,38], [steps, cells, frames, calls]).sent)
JS
```

Expect `760081 223 [ 624485 ]`. The first number caps any invocation
of this binary. The second covers a three-byte request. `at.price(n)`
reads the same frozen quote as `at(n).quote` without creating a Wasm
instance. It works for every installed length, including zero. Use `--ops`
for a deployment limit. Check `run.quote.guest.ops` against a request
limit before reading the data. Word-dependent bounds require the same
`--words` as an individual quote. For multiple readers, use
`loadCertified` with the actual lengths.

A host can request `certify SOURCE MODULE --lengths N --quote-table`.
The `lorenz.table.v1` response contains the ordinary quote at `N` in
`base`, the module ceiling `imageOps` and `rows` indexed from 0 through
`N`. Each row supplies source steps, cells, frames, calls and guest
operations in that order. Replace those fields and the one length in
`base`. Every other field stays fixed. The checker limits `N` to
65,536 and the reader's declared maximum. This takes space linear in
`N` on the host. For the decoder the JSON occupies 331,037 bytes.

## Read a quote

`run.quote` is frozen. The host obtains it in the same certification
that checks the bytes. The unchecked `load` helper has no quote.
Other hosts can read the same record from standard output.

```sh
"$l" certify "$client" "$dir/by-length.wasm" --lengths 6,4 --quote-json
```

The `lorenz.plugin.v1` record includes the ordered `lengths`, the number
of scalar parameters (`wordCount`) and two sets of bounds. For these
lengths `source` reserves 1,249 steps, 16 cells, one frame and at most
one call. `guest.ops` is the instruction ceiling
for **this request shape**. The other guest fields include the program's
`bytes`, fixed `pages`, `locals`, `stack`, `control` and live guest `frames`.

The checker gives byte addresses in `layout`. Here `readerOffsets` is
`[0,2048,4096]`. The first reader starts at zero, the second starts at
2,048 and their reservation ends at 4,096. The final `scratch` output
starts at 4,096. In a pipeline it can start later to make room for an
intermediate result. The last reader boundary excludes alignment padding.
An installed price table shares this layout across lengths.

For a [client with `width <= arg(i)`](PluginWidth.md), supply `--words` with `--quote-json`.
This produces a `lorenz.plugin.v2` record that also binds the ordered
`words`. Use the prediction about the first failed gate only for
these exact values and lengths. Other clients can opt into the same format. Without
`--words` they keep `v1`.

```sh
counted=examples/plugins/topk-count.lor
"$l" compile "$counted" "$dir/top-count.wasm" --pages 1
"$l" certify "$counted" "$dir/top-count.wasm" --lengths 4 --words 3 --quote-json
```

In Node, use `loadCertified(bytes, source, [4], ['--words', '3'])`.
The runner checks the words as well as the lengths before staging
data, even for grants that cannot pay for execution.

## Serve a queue

When serving a queue, reserve steps and instructions **before** running
the guest. The same cells, frame slots and memory page can serve the next
request. Debit calls by `reply.spent`, including refusals. A throwing
callback has already spent a credit. Keep the work reservation and use
the `PublicationError` receipt for its call debit. A reply alone cannot
tell you how much work to refund. Two invalid requests with the same
reply may have taken different paths.

A source budget denial charges zero source steps and no credit. The
guest still runs the gate. For a matching certified request, take the first
insufficient grant in order and reserve `guest.denialOps.steps`,
`guest.denialOps.cells` or `guest.denialOps.frames`. All three are
[instruction ceilings](../Lorenz/Plugin/Denial.lean). A shortage of
call credits is handled after validation and needs the ordinary
instruction reservation. See the [queue test](../tests/plugin_quote.mjs)
for a worked example. The separate host preflight, staging and callback
costs remain outside these figures.

## Choose an algorithm under both grants

A host can offer interchangeable algorithms with different resource
needs. The [frequency study](../experiments/review/FREQUENCIES.md)
compares building a histogram with scanning the events once per query.
At 64 events and two queries the histogram has the lower source price.
Only the rescan fits a ceiling of 3,000 guest operations.

```sh
for name in frequencies frequencies-scan
do
  "$l" compile "examples/plugins/$name.lor" "$dir/$name.wasm" --pages 1
done
LORENZ="$l" node --input-type=module - "$dir" <<'JS'
import {readFileSync} from 'node:fs'
import {selectCertified} from './tools/plugin.mjs'
const choices = ['frequencies', 'frequencies-scan'].map(name => ({
  source: 'examples/plugins/' + name + '.lor',
  bytes: readFileSync(process.argv[2] + '/' + name + '.wasm')
}))
const plan = selectCertified(choices, [64, 2], [1185, 132, 1, 1], {ops: 3000, pages: 1})
if (!plan) throw Error('no algorithm fits')
const events = Array.from({length: 64}, (_, i) => i % 3)
console.log(plan.index, plan.quote.guest.ops, plan.run([events, [0, 2]]))
JS
```

This selects index 1 with a ceiling of 2,965 and sends `[22,21]`.
`selectCertified` takes candidates, reader lengths, the four grants
followed by any scalar words, and optional guest limits. Limits can
name `ops`, `pages`, `bytes`, `locals`, `stack`, `control` and guest
`frames`. Each candidate may include an `options` array of checker
arguments. The host supplies trusted sources and options. It must also
establish that these algorithms are interchangeable for its application.
Matching signatures alone cannot establish that property.

The host certifies every candidate against its source. An invalid
certificate or incompatible signature throws. For these lengths and
words it filters by steps, cells, source frames and the guest limits,
then picks the first remaining candidate with the smallest guest
operation ceiling. An empty selection returns `null` before instantiation.
Otherwise only the winner gets guest memory. Each `plan.run(input, publish)`
uses a fresh copy of the original grant. Zero credits still permit
validation. The selector never retries another candidate. The winner can
[try a backup](PluginDelivery.md) after a refusal if its source allows it.
Certification, selection and host callbacks are outside the guest meter.

## The Wasm interface

All parameters and results use unsigned 32-bit words. One reader
keeps the original `run(n,steps,cells,frames,calls,...words) -> i32`.
A module with `k` readers for `k > 1` exports `run` followed by its count,
such as `run2(n0,steps,cells,frames,calls,n1,...words)`. Extra lengths
come before all word parameters. The JavaScript `load` wrapper accepts
a flat vector for one reader and an array of vectors for more than one.
Use `load(bytes)([batch, policy], [1369, 16, 1, 1, 4400], publish)` for
the payout example.

In the default word layout each reader starts at four times the sum of
all preceding capacities in the fixed, exported `memory`. Scratch
follows the last reservation.
For a common limit, reader `i` starts at byte `4 * i * limit`, counting
from zero, and scratch starts at `4 * k * limit`. With multiple passes,
the immutable i32 global `scratch` gives the byte offset of final output.
Interpret it as unsigned. The two buffers fit the largest odd-numbered
and even-numbered outputs respectively. The scalar layout also reserves
at least one input stride for the first buffer. With a tuple either
buffer can have zero width. Only the initialized reader prefixes
and the required scratch count toward the source reservation. The target
page bill covers every reserved region in full. The default publication
import is `lorenz.publish(byteOffset,elementCount) -> i32`.
[Named routes](PluginDelivery.md) import `lorenz.NAME` for each
specified destination with the same signature. A zero reply refuses.

A [typed lookup](PluginLookup.md) adds one final import
`lorenz.NAME(key) -> (value,present)`. The two i32 results encode
a word and a flag. Return `[0,0]` for a miss or `[word,1]` for a hit.
In Node supply an object of callbacks, one per import, and return
`null` or the word from the lookup callback. The quote's `lookup.limit`
is the deployment limit. Its `source.calls` is the request ceiling
including publication attempts. All these calls share the same grant.

[Packed modules](PluginFiles.md#pack-input-and-output-bytes) export
`runBytes`, `runBytes2` and so on, with the same arguments. Each reader
and scratch element occupies one byte, so offsets are the sum of preceding
capacities. This layout is available for single-stage plugins. The checker
binds the export, byte accesses and page count to `--packed`. Pass
`loadCertified(bytes, source, [n], ['--packed', '--pages', '1'])`.
The resulting `run.quote.elementBytes` is 1. Word quotes omit this field.

For [byte readers with word output](PluginFiles.md#decode-bytes-into-full-words),
use `--byte-input` for both compilation and certification. The exports
are `runByteIn`, `runByteIn2` and so on. Input reservations are contiguous
byte regions. Scratch starts at the next four-byte boundary after them.
Its length counts little-endian words. `run.quote.inputElementBytes` is 1
and `run.quote.outputElementBytes` is 4. Padding uses physical bytes
and adds no source cells. The host accepts numeric bytes and `--bytes`
files. Use `--write-u32le` to preserve the full output range.
Both layouts pass arrays of unsigned numbers to the host callback.

The [Node host](../tools/plugin.mjs) uses the certified layout and
compares grants with `source.steps`, `source.cells` and `source.frames`
before staging data. The [admission proof](../Lorenz/Plugin/Command.lean)
requires the certified lengths and any scalar arguments used for pricing.
The host checks those bindings and the Wasm imports, exports and memory
size. It trusts the checker's response for the submitted bytes. Use a
matching checker and host together. Older quotes without a layout fail.

Only the unchecked `load` path still parses the module header to run
the admission instructions in a separate Wasm function without memory
or imports. This extra work belongs to the host. The guest checks its
own gates on every invocation, including denial.
The host checks the output interval, spends a credit before invoking
the synchronous callback and prevents reentry on the same instance.
Reuse the instance by staging each new input explicitly. Unused memory
can retain old data.
The trusted host can see scratch on invalid input. Only the length
passed to `publish` identifies the current attempted payload.

### Handle callback failures

A callback must return a synchronous Boolean. Returning `false` refuses
the offer. The last refusal gives status 3. Earlier refusals on a
[named route](PluginDelivery.md) allow the next attempt if funded.
Throwing or returning any other type aborts guest execution.
The Node API then throws a `PublicationError` with the original `cause`
and a frozen `receipt` containing `status: null`, the attempted `sent`
payload, the number of attempts spent and the remaining credit count. A downstream error
can carry a separate receipt in the cause chain. The callback may have
performed a side effect before throwing. Never treat the exception as
evidence that it is safe to retry. Errors before a callback, such as a
mismatched input length, have no such debit. Asynchronous callbacks
are unsupported. The [delivery model](../Lorenz/Plugin/Delivery/Protocol.lean)
distinguishes an aborted callback from a Boolean refusal. It bills the
last guest status check conservatively on interruption.

`load` assumes the caller already certified these exact bytes against
the intended source and caps. For submitted bytes, use
[`loadCertified`](#bind-a-module-to-input-lengths). Bounds cover guest instructions, memory pages,
locals and stack resources. They exclude input staging, compilation,
instantiation, host work and scheduling. A call credit limits attempts.
A host that needs a deadline must enforce its own.

See [compiler limits and proofs](PluginCompiler.md#boundary-and-current-limits)
for the checked instruction set and memory guarantees.
