# Can the Wasm proof change admission for existing library code?

**Decision before seeing the test binaries.** Give the automatic
checker one trial on ten functions that predate this experiment.
No suppliers, special author instructions or handwritten loop proofs.
The alternative is to run the same bytes with fuel and withhold the
output until the call returns.

## Fixed selection

| Project and pinned source | Functions |
| --- | --- |
| [zlib 1.3.1](https://github.com/madler/zlib/tree/51b7f2abdade71cd9bb0e7a373ef2610ec6f9daf) | `adler32_z`, `crc32_z` |
| [utf8.h](https://github.com/sheredom/utf8.h/tree/7b5bb1c6da23e990769c81c55d90a7ee6a42cedc) | `utf8nlen`, `utf8nvalid` |
| [PicoHTTPParser](https://github.com/h2o/picohttpparser/tree/dd573d8fa9264c646a400e96ce9f07dea6f156e4) | `phr_parse_request`, `phr_parse_response` |
| [jsmn 1.1.0](https://github.com/zserge/jsmn/tree/fdcef3ebf886fa210d14956d3c068a653e76a24e) | `jsmn_parse` |
| [LZ4 1.10.0](https://github.com/lz4/lz4/tree/ebb370ca83af193212df4dcbadcc5d87bc0de2f0) | `LZ4_compress_default` |
| [WASI libc](https://github.com/WebAssembly/wasi-libc/tree/3f7eb4c7d6ede4dde3c4bffa6ed14e8d656fe93f) | `memchr`, `strnlen` from the packaged archive |

We selected bounded operations relevant to a plugin with a byte
buffer. We looked up interfaces to check that these calls exist.
This is a convenience sample. The functions share libraries and a
compiler. Neither entire applications nor uptake by authors are tested.

Compile the upstream sources unchanged with one ordinary C adapter per
entry. Expose `run(n) → i32`, a byte buffer and any output needed. Set
the first argument limit to 4,096 bytes. Use Clang and LLD 21.1.8
targeting wasm32-wasi, `-O2 -flto`, link without an entry point and
strip symbols. LTO allows ordinary inlining across the adapter. Leave
unrolling, vectorization, jump tables, library calls and the functions'
own algorithms alone. Use the system WASI library as distributed.
Do not substitute a function, tune flags per entry, precompute answers,
edit Wasm or hand-simplify a loop. Record build failures as uncovered.
Resolve harness or toolchain mistakes before scoring and record
material corrections. Verify the output independently of the budgets.

## One round for the checker

The starting [checker](https://github.com/elazarg/lorenz/tree/809d490b01ab8b45a7db7e0cab0cfe639fd88d9c/experiments/compiler/ceilings)
accepts a restricted instruction language. Before building or inspecting
any scored Wasm, allow at most one general change motivated and tested
on separate development functions. Record the decision, source revision,
build recipe, inputs and scorer **before** any scored check. No retry
after seeing coverage.

The unit is a distinct binary and its actual `run`. Require WABT
validation, automatic search and successful Lean kernel replay with the
existing axiom audit at 4,096. Use the existing driver limits of 120 s
for search and 240 s for Lean per attempt. A crash, timeout, uncheckable
output or unsupported instruction counts against coverage. On a success,
also try the smaller class limits 64, 128, 256, 512, 1,024 and 2,048.
Take the lowest proved budget covering the request. Keep a rejected
program out of the proof-based queue even if a small input is cheap.

Confirm that a separate guest looping forever at one admitted length
is refused. Repeat a known positive control from the original corpus.
If a proved quote ever cuts off a request, stop and investigate before
drawing conclusions. Check that every metered completion agrees with
the unmodified guest and the reference result.

## Queue control

Give each policy the same order and one total balance. Use each of
the seven lengths above for every built function, with two calibration
inputs and four separate test inputs per length. Set the balance to
the sum of all calibration charges, so that a workload costing the same
on average would exhaust it halfway through the test. Calibration runs
are for setting the experiment and estimating costs only. No application
request supplies its true charge before the decision.

- **Proof.** Skip a call without a covering proof or enough balance for
  the quote. Fund it at the quote and refund the remainder.
- **Fuel.** Attempt the next call with all remaining fuel. Consume
  exactly what it uses up to a cutoff. This host needs no quote.
- **Measured estimate.** At each function and length, reserve the larger
  calibration charge plus 25%, rounded up. Skip if it cannot fit.
  Use that reservation as the fuel cap and refund the remainder.

Each attempted call gets fresh private state. Publish only on normal
return. Charge attempted guest operations under the same meter, including
any ultimately discarded work. Omit initialization, calibration,
meter overhead and host costs, and make those exclusions visible. Report
completions, skips, cutoffs, discarded fuel and final idle balance.
Also report the covered subset separately if nonempty. These policies
assume effects can be deferred. They cannot decide the case of an
irrevocable effect during a call.

## Decision

Stop treating the checker as a prospective general deployment tool if
**either** fewer than six of the ten are certified automatically or
the fuel control completes at least as many requests with the same
publication guarantee and discards no more instructions than the
proof policy leaves idle. Keep proved results and report the failures.
Even a positive result would still need an outside host with a matching
meter and a real deployment decision. The separate
[Shopify compatibility check](../../compiler/ceilings/Host.md) found no
such match.
