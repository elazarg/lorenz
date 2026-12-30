# Replay single-reader and multi-reader plugins in Talos and WABT

From the Lorenz root, use the repository's Lean toolchain, Python 3.10+,
Node and WABT. This run used Lean 4.37.1, Node 22.22.1 and WABT 1.0.36.
The WABT trace reader depends on that version's flat listing and trace format.

```sh
lake build lorenz
experiment=experiments/compiler/talos
scratch=$(mktemp -d)
python3 -B "$experiment/runtime.py" "$scratch/runtime"
LEAN_PATH="$scratch/runtime" python3 -B "$experiment/run.py"
```

Only the last command is needed for another replay. The setup script
fetches eleven Lean files from [Talos 33d92eb2, 21 November 2026](https://github.com/cajal-technologies/talos/tree/33d92eb2ce0c90786dfc58ee9e590e3c74079024).
It checks each SHA256 before use and builds the execution slice in the
scratch directory. For offline setup append `--source PATH` pointing to that
revision's `interpreter/` directory. Talos is [AGPL-3.0](https://github.com/cajal-technologies/talos/blob/33d92eb2ce0c90786dfc58ee9e590e3c74079024/LICENSE).
No Talos source or dependency enters the Lorenz build.

Upstream pins Lean and Mathlib 4.36.0. The executable subset uses only
Lean Init. In `Semantics.lean` the script omits the big-step evaluator
and general initializers. These modules have no globals, tables, data or
start function. In `SmallStep.lean` it retains the executable transitions,
initialization and bounded runner verbatim, omitting the relational proof
development. This experiment does not check the upstream proofs.

## Frame decoding

Compile and certify [receive.lor](../../../examples/plugins/receive.lor)
and its `--replace` variant before constructing the inputs. Both builds
reserve `8*n + 11` steps, `2*n` cells and one frame at input length `n`.
The same target caps allow one page, 151,599 operations and one host call.
On `42,0,0,7,0,1` both send `[42,0,7]`. The original executes 226 operations
and the replacement executes 234, even though its certified maximum falls
from 151,599 to 143,407 for the reference builds. The selected builds
use 202 and 214 operations on this input, with maxima of 135,215 and
127,023. Both selected modules occupy 312 bytes.

Each build gets 16 calls. These cover every status, zero, one and multiple
credits, short budgets, unsigned words and an empty publication distinct
from no attempt. A malformed 4,096-word input must finish its scan after
writing one scratch word. A 4,097-word frame must fail the length gate
without a load or store.

## Payouts with two readers

[The uniform client](../../../examples/plugins/payout.lor) and
[the length-specific client](../../../examples/plugins/payout-lengths.lor)
each run with the original and replacement providers. Let `b` be the
batch length, `p` the policy length and `n = max(b,p)`. The clients use
the following grants, including four steps for publication.

| Client | Steps | Cells | Steps and cells for lengths (2,4) |
| --- | --- | --- | --- |
| Uniform | `31*n*n + 37*n + 31` | `b+p+n` | 675 and 10 |
| Length-specific | `21*b*b + 10*b*p + 37*b + 31` | `2*b+p` | 269 and 8 |

Each of these four builds gets 30 calls. The first 16 batches come from
[the reader tests](../../../tests/plugin_readers.py), including a shorter
policy following a longer one, duplicate payees and a match at the last
pair in a full policy. Extra cases deny each gate, exhaust credit or refuse
publication. At lengths (2,4), grants of (269,10) and (675,8) each isolate
one gate. Only the length-specific client admits those grants. Either
reader at 513 words must fail admission without touching memory.

On the first batch, both providers send `[501,3200,733,1200]`. The
replacement stops searching when it recognizes the repeated payee.
It performs 25 loads instead of 32. Both perform four stores.

| Client | Original operations | Replacement operations |
| --- | ---: | ---: |
| Uniform | 1,083 | 895 |
| Length-specific | 1,091 | 903 |

## Indexed reads

The 15 [gather](../../../examples/plugins/gather.lor) requests and four
nested [follow cases](../../../tests/plugin_lookup.py) specify the
expected reader and word index of each load. For each `local.tee`,
Talos checks that the index remains on the stack and is copied
to the designated local. WABT and Talos compare all these slot/value
pairs with the expected selectors, including misses.

- Gathering indexes `[2,0,1,2]` from `[8,0,4294967295]` takes eight loads
  and four stores. After shortening the table to `[9]`, a request for
  index 1 reads only the index at byte 16,384. The stale word at byte 4
  stays unread. Indexes 2³⁰, 2³¹ and 2³²−1 also miss before conversion
  to byte offsets. At full capacity, index 4,095 succeeds and index 4,096 misses.
- In `follow`, the requests `[3,4294967295,0]` and table `[2,10,20]`
  produce selectors `[4,0,2]`. The first miss rolls back one emission.
  Adding one to the next request wraps to zero and the nested lookup
  reuses the selector local. The guest loads byte addresses
  `[0,4,128,136]` and exits the loop before the third request.
  The other admitted case misses in the inner lookup and sends `[7,42]`.

## What the 342 calls check

The script runs 171 calls on the reference builds and repeats them on
the selected builds. Each `trace --wasm` uses the actual file handed to
the other engines.

- Node executes the original binaries and reports status, attempted payload
  and credits. The [Python meter](../../../tests/plugin_meter.py) executes
  WABT's validated disassembly. Lorenz `trace` checks the same outcome and
  path costs on every row, using `--bytes` above the CLI's CSV limit.
- Talos reads the unchanged disassembly with its [strict decoder](https://github.com/cajal-technologies/talos/blob/33d92eb2ce0c90786dfc58ee9e590e3c74079024/interpreter/Interpreter/Wasm/Decoder/Wat.lean#L3439-L3444).
  Its host reads live memory and returns the requested acknowledgement.
  Charge the explicit [return](https://github.com/cajal-technologies/talos/blob/33d92eb2ce0c90786dfc58ee9e590e3c74079024/interpreter/Interpreter/Wasm/SmallStep.lean#L1060-L1064)
  and [host call](https://github.com/cajal-technologies/talos/blob/33d92eb2ce0c90786dfc58ee9e590e3c74079024/interpreter/Interpreter/Wasm/SmallStep.lean#L1199-L1218)
  once each. Exclude only `exitControl` transitions.
- WABT `wasm-interp` runs a temporary copy with input data, a reporting
  host and neutral `i64.const`/`drop` markers before original opcodes. Count
  marker visits because WABT lowers branches to internal jumps. Read operand
  height before each marker, subtracting local slots. Markers encode the
  active label depth. Back edges resume inside loops. Delimiters are free.

Node reuses one instance per binary. Talos and WABT stage the same
reader prefixes and stale suffixes for admitted calls. Denied calls
receive their declared lengths with no staged data in these two engines.

Talos, WABT and the Python meter must agree on status, attempted payload,
operations, operand and control peaks, ordered load addresses and store
counts. Talos and WABT also compare every store address and value, and
all final parameter and local slots. For multiple readers the
last temporary must hold the maximum length even on denial. Each read
must fall inside an initialized prefix. Each store must extend scratch
by one word or overwrite an existing word. Talos checks the inputs and
scratch again at return and stops after 310,000 transitions per call.
The two external replays share WABT's disassembly step. Counts exclude
input staging and host work.

To replay another plugin, call `check(*build(folder, source), cases)`
with a list of `Case` values. Give one vector per reader and list
the four grants before any word parameters. The harness selects `run`
or `runN` and stages the vectors at the compiled stride. Optional
`reads`, `stores`, `scratch` and `tees` expectations check ordered load
addresses, store count, final scratch contents and selector slots and values.
