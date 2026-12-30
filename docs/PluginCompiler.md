# Choose a WebAssembly build under limits

Compare builds by instructions, module size or stack use. A plugin's
[source grant](Plugins.md#set-a-portable-price) controls whether a call
can proceed. The target limits restrict the code that implements it.
Use [the host guide](PluginHost.md) to check a submitted binary for a
particular request.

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
"$l" compile "$src" "$dir/read.wasm" --pages 1 --ops 135215
```

## Select and trace a build

Compare the default decoder from the setup block with the reference
build on the same six words.

```sh
"$l" compile "$src" "$dir/reference.wasm" --baseline
"$l" trace "$src" --wasm "$dir/reference.wasm" 42,0,0,7,0,1 59 12 1 1
"$l" trace "$src" --wasm "$dir/read.wasm" 42,0,0,7,0,1 59 12 1 1
```

The reference uses 226 operations here. The selected version takes 203.
Both send `[42,0,7]`. `trace --wasm` first checks that the supplied module
implements this source. With no module, `trace` follows the default build.
For a different provider, pass the same `--replace` to each command.

A smaller module can need more stack. The selected decoder uses four
operand slots and 307 bytes. Add `--stack 3` and the compiler keeps
a branch, yielding 312 bytes. The two modules have the same operation
ceiling. The [comparison](../experiments/review/OPTIMIZE.md) includes a
case where `--min bytes` and `--min ops` choose different instructions for
the same conditional.

For the [integer encoder](../examples/plugins/varint.lor), a 350-byte
limit keeps the 308-byte loop. A 350,000-instruction deployment limit
selects a 443-byte expansion. Both builds reserve 77 steps, six cells,
one frame and one call for a single input word. Both send `[229,142,38]`
for 624485. No current plan fits both limits together.

```sh
integer=examples/plugins/varint.lor
"$l" compile "$integer" "$dir/tiny.wasm" --bytes 350
"$l" compile "$integer" "$dir/fast-int.wasm" --ops 350000
node tools/plugin.mjs "$dir/tiny.wasm" 624485 77 6 1 1
node tools/plugin.mjs "$dir/fast-int.wasm" 624485 77 6 1 1
```

## How the compiler selects a plan

`compile` and `target` try the reference plan, checked scalar and
branch simplifications, and a plan that combines matching writes using
`select`. For a computed repeat, a [checked countdown](../Lorenz/Plugin/Countdown.lean)
can replace the static cursor and the separate test of the remaining
count. The compiler checks the initial word bound and rechecks that
the body preserves the private counter.

The [instruction meter](../Lorenz/Plugin/InputCost.lean) also tracks
which locals are bounded by reader lengths. If a countdown starts at
`min(count, len(history))`, it can execute at most `len(history)`
visits. The meter uses the limit at deployment and each reader's
length for a request. A pipeline may use a proved upper bound on
an intermediate length. A write on just one branch can invalidate
the old bound. These proofs tighten the guest instruction ceiling
without changing code or admission. For the
[ten-reading sensor](PluginWidth.md#pass-sensor-readings-through-six-stages),
`--lengths 10 --words 10,10,10,2,10,4` certifies 10,692 guest
instructions. The source reservation is still 6,070 steps.

For two to eight literal visits, the compiler can [expand](../Lorenz/Plugin/Unroll.lean) a body
without nested loops, up to 512 syntax nodes after copying. It keeps
one exit around the copies so a `break` skips the remaining visits.
Plans are ranked by the chosen cost (`--min ops` by default). The
remaining costs break ties, starting with operations
and bytes. Use `--baseline` to reproduce the reference bytes. The source
gates are identical. Every generated module must
pass the independent instruction reader. If none fit, the search
has only ruled out the plans it tried.

For up to three stages the [search](../Lorenz/Plugin/Pipeline/Choices.lean)
tries every combination of the eligible implementations. For longer
pipelines it merges duplicate bodies at each position, then tries at
most 32 combinations. This includes uniform choices and mixed choices
based on estimated helper costs. The checker always prices and rereads
the complete module before accepting it.

Each helper combination can use an inline gate or a gate with shared
locals. Use `--min locals` to favor the smaller local count. For example,
the [counted top-k module](PluginWidth.md#price-the-count-supplied-by-the-caller)
uses 29 locals and 828 bytes by default, or 28 locals and 935 bytes
with `--min locals`. The reference build
uses the inline gate when it fits the expression limits, otherwise it
computes shared widths. Both forms decide the same source grant.

## Minimize the cost of one request

Use `--min request-ops` with `--lengths` to minimize the certified
quote for a particular request. Include `--words` when the bound depends
on a word argument. All deployment limits still apply. Ties use the
ordinary deployment order. The [minimum proof](../Lorenz/Plugin/Search.lean)
compares the checked candidates that fit the deployment limits.

```sh
packet=experiments/review/request/packet.lor
"$l" target "$packet" --bytes 840 --lengths 2048 --words 8
"$l" target "$packet" --bytes 840 --lengths 2048 --words 8 --min request-ops
```

This client validates all 2,048 timestamps, then encodes up to eight.
At 840 bytes only one stage can have its repeat expanded. The default
optimizes the largest deployment request. It quotes 214,131 guest
operations here. Expanding the validator loop instead quotes 195,915,
but raises the deployment bound from 471,171 to 508,035. Both choices
need the same source grant. The [test](../tests/plugin_objective.py)
checks where the preferred build changes and replays both in Wasm.

## Bound intermediate data

For multiple stages the deployment ceiling follows each reader separately.
If stage one can emit at most two words and stage two also reads a
four-word policy, the two scans cost at most two and four visits.
If stage one can expand to 14 words, the policy scan still needs only
four visits. The [bound](../Lorenz/Plugin/Pipeline/Ceiling.lean) uses
the producer's promised width even when the memory layout reserves a
larger stride. The [test](../tests/plugin_chain.py) checks both directions.

With `--lengths` the checker can also prove that a particular producer
writes less than it promises. The [gather client](../examples/plugins/gather-frame.lor)
allows a write for every word of the longer reader. Its implementation
only emits while visiting indexes. With one index the formatter therefore
receives at most one word, even for a full table.

```sh
select=examples/plugins/gather-frame.lor
"$l" compile "$select" "$dir/select.wasm"
"$l" certify "$select" "$dir/select.wasm" --lengths 4096,1 --request-ops 211
"$l" certify "$select" "$dir/select.wasm" --lengths 1,4096 --request-ops 290956
```

Both requests have the same source gate. The first can require all 211
instructions. The second can require all 290,956. The [handoff proof](../Lorenz/Plugin/Pipeline/Bound.lean)
bounds the retained output by both the published width and the writes
possible in the linked body, including any later discarded writes.

## Boundary and current limits

The [host interface](PluginHost.md#the-wasm-interface) specifies the
argument order, layout, publication callback and checks before staging.

This target supports single-reader scans, zip and merge in any nesting
order, along with word parameters, linked scalar helpers, local
assignments, conditionals, checked indexed reads, emissions and pending
updates. Read-only array calls can use the [search subset](PluginQueries.md#call-a-read-only-array-function).
A function with `finish` or `update` uses one extra local for
the output checkpoint. Both gates accept sums, products, `bits(n)`
and the bit length of an individual reader length. The
compiler also handles maxima inferred from branches. For example, a
stream that copies the input or emits two words needs `n + max(n, 2)`
cells. A [checked crossing](../Lorenz/Loan/Crossing.lean) lets the guest
choose the larger arm by comparing the length with 2. When the checker
cannot find a single switch, the guest compares the two values. A
[bit length](../Lorenz/Plugin/Depth.lean) takes five tests even for zero.
The guest checks length before evaluating either price. A pipeline can
[save a private width](../Lorenz/Plugin/Pipeline/Price.lean) once and
reuse it in later calculations. It can also save the maximum space used
by adjacent stages. Each expression still has limits of 32,768 nodes
and depth 512. The assignments count toward the local and guest
instruction limits. A step refusal skips assignments needed only by
the cell check when they follow the last local used by the step price.
The reader checks the order and operands in the submitted bytes. It
also accepts the earlier layout that computes both groups up front.
The denial ceilings reflect the actual layout.
The input, scratch and 32-bit step ceiling must fit at the declared
limit. General owning pools are outside this open target. A closed
pool still uses its [receipt ABI](Compiler.md). For larger inputs,
[pass files or check the CSV limits](PluginFiles.md#supply-more-than-one-reader).
Each file's word count must fit an unsigned 32-bit word. The guest
checks the capacities declared by the entry.

## What the checker proves

[The binary reader](../Lorenz/Plugin/Read.lean) recognizes a structured
instruction grammar guided by the prepared plan. It reads operands
and section sizes from the submitted bytes. It can reject equivalent
binaries using a different loop structure.

For a direct plugin the checker also [decodes the admission
instructions](../Lorenz/Wasm/PrefixDecode.lean) from the exported
function. This covers word, packed and byte-input layouts and one or
more publication imports. An [instruction evaluator](../Lorenz/Wasm/Prefix.lean)
runs the length, step, cell and frame gates. It has no load, store or
call instruction. [`GateCode.admission`](../Lorenz/Plugin/Prefix.lean)
proves agreement with the source decision for every representable input
shape, scalar argument and grant of the right arity. On denial the
function has returned zero. On admission the operand stack is empty
and the locals are ready for the body.

The [two warehouse images](../Proofs/BookingGate.lean) have the same
admission cost on all arguments. A [separate engine test](../experiments/compiler/talos/README.md#distinguish-admission-from-validation)
checks the four ways to deny a request.
[Pipeline wrappers](../Lorenz/Plugin/Pipeline/Admission.lean) have
their own admission proof, including the lookup import and shared
price calculations. Their helper bodies still use the structured model.

For every certified direct word guest with the default `lorenz.publish`
port, the checker also compares the [whole instruction tree](../Lorenz/Plugin/DirectPlan.lean).
The [statement proof](../Lorenz/Plugin/DirectBody.lean) includes
[indexed reads and updates](../Lorenz/Plugin/DirectIndex.lean),
[zipped traversals](../Lorenz/Plugin/DirectTraverse.lean) and
[merges](../Lorenz/Plugin/DirectMerge.lean), even in nested loops. [DirectPlan.execute](../Lorenz/Plugin/DirectDispatch.lean)
starts the [interpreter](../Lorenz/Wasm/DirectInvoke.lean) from the bytes
alone, with the ABI arguments, memory, host and a recursion bound. It
proves the returned status, attempted publication, executed instructions
and peak operand and label depths. The measured instruction count
suffices for recursion. The interpreter does not accept a plan or
source-level cost.

[Both frame decoders](../Proofs/ReceiveInstructions.lean) have this
proof for every input and grant. They may start with different stale
memory. Their host replies depend only on the offered words.
The decoder shares integer readers with the checker. Agreement with
standard Wasm and each execution engine remains an assumption.

[`Memory.invoke`](../Lorenz/Plugin/Deployment.lean) first requires
the reader to accept the bytes. It then runs the plan in the
[plugin machine](../Lorenz/Plugin/Machine.lean). That machine models
some sequences as one action. For example, an ordinary reader advance
does a guarded load, updates a local and charges five operations.
[The memory proof](../Lorenz/Plugin/Memory.lean) relates the result,
access restrictions and bill in one simulation. A matching mistake
in the reader, emitter and model could survive these checks. The
[external replays](../experiments/compiler/talos/README.md) independently
test instruction behavior and counts on examples.

Execution starts with lengths and flat memory. On admission only each
input prefix must be initialized. A reader load stays within its
initialized prefix. An update can load a scratch word only between the
current checkpoint and output length. It writes to that same position.
Every store stays within the largest scratch prefix the source pass
writes, including discarded segments. Without `finish` the prefix is
exactly the output, even for a rejected frame. Denial needs no initialized words. Old
scratch data cannot influence the result. The [path cost proof](../Lorenz/Plugin/MemoryMeter.lean)
uses those same loads, stores and control decisions. It accounts for
each back edge and exit test actually reached and proves agreement with `trace`.

### Replay the independent checks

Use a **source checkout** with Python 3, Node.js and WABT to test
the correspondence between the model and real Wasm implementations.

- `python3 -B tests/plugins.py`
- `python3 -B tests/plugin_readers.py`
- `python3 -B tests/plugin_update.py`
- `python3 -B tests/plugin_files.py`
- `python3 -B tests/plugin_delta.py`
- `python3 -B tests/plugin_topk.py`
- `python3 -B tests/plugin_cap.py`
- `python3 -B tests/plugin_caps.py`
- `python3 -B tests/plugin_infer.py`
- `python3 -B tests/plugin_telemetry.py`
- `python3 -B tests/plugin_alarms.py`
- `python3 -B tests/plugin_frequencies.py`
- `python3 -B tests/plugin_same.py`

A separate [Talos and WABT replay](../experiments/compiler/talos/README.md)
checks 1,280 plugin requests across 70 builds, plus 426 [owning
calls](Owners.md) across 16 more. These include both decoders,
all four framed payout combinations, nested indexed reads, counted
loops, updates to pending output, delta coding, top-k selection,
interval searches, packed telemetry reports, alarm packets and both
frequency algorithms.
The external interpreters agree on final locals, ordered memory accesses
and path costs. They share WABT's disassembly step. Node runs the original
binaries and also checks the entire memory page after each framed payout.
