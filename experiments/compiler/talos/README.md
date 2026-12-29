# Replay the frame plugins in Talos and WABT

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

## What the replay checks

Compile and certify [receive.lor](../../../examples/plugins/receive.lor)
and its `--replace` variant before constructing the inputs. Both builds
reserve `8*n + 11` steps, `2*n` cells and one frame at input length `n`.
The same target caps allow one page, 151,599 operations and one host call.
On `42,0,0,7,0,1` both send `[42,0,7]`. The original executes 226 operations
and the replacement executes 234, even though its certified maximum falls
from 151,599 to 143,407.

Each build gets 16 calls. These cover every status, zero, one and multiple
credits, short budgets, unsigned words and an empty publication distinct
from no attempt. A malformed 4,096-word input must finish its scan after
writing one scratch word. A 4,097-word frame must fail the length gate
without a load or store.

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
  host and neutral constant/drop markers before original opcodes. Count
  marker visits because WABT lowers branches to internal jumps. Read operand
  height before each marker, subtracting local slots. Markers encode the
  active label depth. Back edges resume inside loops. Delimiters are free.

All three meters must agree on status, payload, operations, operand and
control peaks, loads and stores. The replay also checks
the publication offset and written scratch words, including on failed
validation. WABT logs the effective addresses. Talos checks the input after
return and stops after 310,000 transitions. Counts exclude input staging
and host work. The two external replays share WABT's disassembly step.
