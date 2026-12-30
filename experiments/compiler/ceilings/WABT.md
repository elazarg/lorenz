# Cross-check instruction charges in WABT

Run from the repository root with the [pinned compiler](../../review/suppliers/PIN.md).
Skip the first two commands if `$images` already contains all twelve
rebuilt images named by seat.

```sh
images=$(mktemp -d)/modules
node experiments/compiler/ceilings/subjects.mjs "$images"
node experiments/compiler/ceilings/wabt.mjs "$images"
```

This requires Node, a C++17 compiler and WABT including its headers,
library and tools. The replay passed with WABT 1.0.34 and 1.0.36.
The [driver](wabt.mjs) checks the hash of each image against the
[original record](../../review/ceilings/primary.jsonl). It runs the
same bytes in Node and the [WABT interpreter](interp.cc), then runs a
copy with the existing [fuel meter](../../review/policy-control/meter.mjs)
in Node. Each call starts a fresh instance.

For every request the three executions agree on status or interruption,
ordered lookup keys, and publication address and payload. WABT and the
meter agree on attempted guest instructions and the count of loads and
stores. Each charge fits the [deployment ceiling](README.md). The 144 requests cover all 52 loop back edges across the twelve
submissions, counting duplicate images separately. There are 44 back
edges across the ten distinct binaries. The requests include 36
one-unit grant shortages with no memory access and 20 interruptions in
an import. Altogether the original guests attempted 71,347 instructions.

WABT lowers control flow. The driver aligns its execution trace with
`wasm-objdump -d`, following branch conditions from WABT. It charges
`block` and `loop` at entry, skips `end` and resumes inside a loop on a
back edge. The interpreter can emit two jumps for one `br_if`. The
replay charges it once. It charges an explicit `return` and skips the
interpreter's implicit return. A stopped import still costs one call.
Host work, initialization and the separate `input()` invocation are
excluded.

These small inputs keep traces short. The replay tests the metric and
engine agreement on these examples. It does not check every path or
establish equivalence between Lean and the Wasm specification.
