# From V source to checked WebAssembly

After `lake build`, run these commands from the repository root. The V
executable builds and checks the binary. Node runs it without V or Lean.

```sh
v=.lake/build/bin/v
out=$(mktemp -d)
"$v" target examples/ingest.v
"$v" compile examples/ingest.v "$out/ingest.wasm" --ops 18 --stack 2
"$v" certify examples/ingest.v "$out/ingest.wasm" --ops 18 --stack 2
node tools/run.mjs "$out/ingest.wasm" 56 9 2
"$v" trace examples/ingest.v 56 9 2
```

The last two commands produce the same trace. At nine cells the first
reservation falls two cells short. The program drops the decoder and
retries. At eleven cells the first attempt succeeds. Both paths deliver
the same arrays. They use different resources and leave different records.

```sh
node tools/run.mjs "$out/ingest.wasm" 50 7 2
node tools/run.mjs "$out/ingest.wasm" 50 9 2
node tools/run.mjs "$out/ingest.wasm" 50 11 2
```

The middle invocation prints `denied` and exits with status 1. The first
one succeeds with two charged refusals. The last one succeeds without a
refusal. A program that always delivers those final arrays would fail
validation.

## Choose a target budget

The pool arguments are unsigned 32-bit **V** steps, cells and frames.
`--allow` limits the initial named grants at compile and certification
time. Target limits apply to a different machine. For example, the V bill
can stay at 56 steps while the target instruction ceiling falls from 22
to 18. Both bills include the work required to reach their result.

| Option | What the validator checks |
| --- | --- |
| `--ops N` | Executed WebAssembly instructions per invocation, including dispatch, local stores and an explicit return. `else` and `end` delimit blocks. |
| `--stack N` | Maximum simultaneously live i32 operands. |
| `--control N` | Maximum nested `if` labels on a path. One function activation is assumed. |
| `--locals N` | Parameters plus declared i32 locals. |
| `--pages N` | Fixed 65,536-byte linear memory pages. |
| `--bytes N` | Length of the complete binary module. |

Combine caps freely. `target` shows alternatives that trade one resource
for another. `--min bytes` ranks fitting plans by module size. Any cost in
the table works, with `ops` as the default. `--baseline` selects a reference
lowering. A search miss reports the checked alternatives. It gives no
impossibility proof. `compile` creates a new file after validation and
refuses to overwrite an existing file.

```sh
"$v" target examples/ingest.v --baseline
"$v" target examples/ingest.v --control 0
"$v" target examples/quotas/retry.v --allow Calls=5,Slots=1
"$v" compile examples/stock/receipts.v "$out/stock.wasm" --min bytes
"$v" certify examples/stock/receipts.v "$out/stock.wasm" --allow Boards=3,Chips=5,Calls=4
node tools/run.mjs "$out/stock.wasm" 85 8 1
```

## What is compiled

A closed linked pool has no input arrays or external services. The only
open values are its three allowances. V specializes the program on
intervals of free cells, using the proof that all reservation decisions
stay fixed until the next possible change. On a funded path it stores
each refusal's absolute threshold. Subtract the actual opening cells
to recover the shortfall. On a denied path saturating subtraction could
destroy that relation, so the partition first isolates the denied part
at the required peak. The compiler retains the step and frame gates.

The resulting module implements `run(i32, i32, i32) -> i32`. It returns
zero for denial or an offset into the exported `memory`. Each complete
receipt contains all three peaks and signed net debits, each drop with
its capacity and words, reservation decisions and all quota movements.
The host [reader](../tools/run.mjs) restores distances and renders the
trace. It does no V evaluation. All records are visible to the host.
Do not put secrets in a compiled pool.

The [search](../V/Wasm/Dispatch.lean) tries storage comparisons, eager
selection, conditional dispatch, common gates and sharing of identical
receipts. A comparison produces zero or one, so multiplying an address
by the flag can replace a conditional. Small tables try every consecutive
split under a local dominance rule. Above sixteen entries search uses
balanced splits and limits the alternatives retained at each node.

## Evidence and assumptions

1. [Specialization](../V/Wasm/Pool.lean) proves coverage and exact behavior
   from the elaborated program. Named source headers and grant caps are
   checked before code generation.
2. The [binary reader](../V/Wasm/Decode.lean) accepts a restricted
   [WebAssembly Core 1](https://www.w3.org/TR/wasm-core-1/) grammar. It
   reconstructs a single typed function with no calls, imports, writes to
   memory or loops. It checks section boundaries, reads initialized locals
   and requires one result per branch.
3. [Abstract interpretation](../V/Wasm/Analyze.lean) of that function
   bounds values and path costs on each input region. The
   [validator](../V/Wasm/Validate.lean) checks admission and reads each
   expected receipt from the actual data segment. `certify` can check a
   different generator's module without rerunning the optimizer.
4. `Certificate.run` in [Certificate.lean](../V/Wasm/Certificate.lean)
   proves successful metered execution for any target allowance covering
   the validated bill. `Pool.refines` covers **all** representable
   budgets. `Pool.delivers_iff` transports a V goal in either direction,
   including spending and ordered data. A relink needs fresh validation.

The theorem ends at V's executable model of the decoded subset. It assumes
that the host supplies the indicated arguments, sufficient resources
and the certified bytes, and leaves the data segment intact. The mapping
from this model to the external WebAssembly specification, the runtime,
JIT and hardware is tested empirically. There is no bound on native stack
bytes, elapsed time, compilation, module instantiation or host receipt
processing. The file loader, CLI and Lean executable have the assumptions
listed in [Verification](Verification.md). Only run trusted modules or
bytes you have certified against your intended source.
