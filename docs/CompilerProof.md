# A proof about the bytes of a Lorenz client

[CompilerProof.lean](../tests/CompilerProof.lean) fixes a Lorenz pool, its
imported provider and a 153-byte WebAssembly module. Lean checks that
**at every storage allowance from 3 through 4,294,967,295 cells**, running
that module with 11 Lorenz steps and one frame produces a receipt with exactly
one `Calls` unit spent and four returned. No assumption about a successful
compiler invocation appears in `CompilerProof.refund`.

Run the proof and its negative controls from the repository root.

```sh
lake build Lorenz.Wasm.Source
lake env lean --run tests/CompilerProof.lean
```

After `lake build lorenz`, compare a freshly compiled artifact with the Lorenz trace.

```sh
lorenz=.lake/build/bin/lorenz
out=$(mktemp -d)
"$lorenz" compile examples/quotas/exact.lor "$out/worker.wasm" --allow Calls=5 \
  --ops 12 --stack 2 --control 2 --locals 3 --pages 1 --bytes 153
"$lorenz" certify examples/quotas/exact.lor "$out/worker.wasm" --allow Calls=5
node tools/run.mjs "$out/worker.wasm" 11 3 1
"$lorenz" trace examples/quotas/exact.lor 11 3 1 --allow Calls=5
```

A later compiler may select different bytes. The proof keeps the
original module fixed so a changed optimizer need not invalidate it.
The negative controls reduce the caller's grant to four, lower the
target instruction limit to eleven, and change the last refund to three.
Each change independently fails checking.

## What the kernel checks

`Source.checkPool` reads the [pool](../examples/quotas/exact.lor) and
[provider](../examples/quotas/exact.lorlib) as strings under logical import
names. It checks the caller's grant list, an independently specified
header and a portable contract. `Source.checkWasm` resolves the same
strings, decodes the literal bytes and validates the returned receipt
on every region of the Lorenz input space. The proof uses `decide +kernel`
for these closed checks. No call to the pool optimizer is necessary.

[Source.checkWasm_sound](../Lorenz/Wasm/Source.lean) connects both checks to
the same parsed client and its typed program. `Source.delivers` applies
the linked header at any storage size in the ABI. The test separately
checks the declared grant, since an allowance of five would also
authorize a request for four. `Verified.settles` accounts for each
granted unit, which determines the refund from the payment.

## Other clients

For the named pool compiler, `Wasm.Pool.deploy` combines the header
check, optional grant policy and a solution certified under the target
limits. Its `Verified` proof also covers headerless pools and binaries
from independent generators.

| Conclusion | Lean theorem |
| --- | --- |
| The selected module executes under the requested limits, including on Lorenz denial. | `Deployment.execute` |
| Every ABI input gives exactly the linked admission result, charge and trace. | `Verified.exact_run` |
| Source and target satisfy the same delivery goals at each ABI input. | `Verified.goal_iff` |
| Admitted receipts account for step debit and full cell and frame refunds. | `Verified.admitted` |
| If grant caps are supplied, all movement names are authorized and every prefix stays within them. | `Verified.authorized` |
| A new provider with the same pool declaration and fresh checks still meets the header. | `Verified.relink` |
| A newly validated module for any conforming provider preserves the portable observation. | `Source.Guarantees.compiled` |

The source, target and caller limits are independent. The proof ends at
the metered model of decoded WebAssembly. Filesystem loading, selecting
the bytes sent to an engine and that engine's behavior remain outside
the theorem. See [Compiler](Compiler.md#evidence-and-assumptions).
