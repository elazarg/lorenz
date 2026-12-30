# Can the checker answer a question a host already asks?

First try Shopify Functions. Developers report [recurring cutoffs](https://community.shopify.dev/t/instruction-count-limit-exceeded-error-every-3hrs/4999)
and [disruption on large carts](https://community.shopify.dev/t/cart-transform-instruction-count-limit-exceeded-error/35064).
A merchant could lose a result. That is evidence for a problem.
It tells us neither its frequency nor whether someone would adopt
a static check.

## Stop before the application trial

For up to 200 cart lines, [Shopify publishes](https://shopify.dev/docs/api/functions/latest#limitations)
a limit of 11 million instructions and 128 kB of input. Both limits
scale above 200 lines. The [target interface](https://shopify.dev/docs/apps/build/functions/programming-languages/webassembly-for-functions)
takes no arguments and returns no values. Our [decoder](../../../Lorenz/Wasm/Ceiling/Decode.lean)
requires a defined `run` taking at least a length and returning an i32.
Even if the module also exports a function of our type, a proof about
that function would leave the actual target unchecked.

We ran the reader on **all 18** [compiled runner fixtures](https://github.com/Shopify/function-runner/tree/0ac9485c18f2691844a6e5d76835a513d6f99fc5/tests/fixtures/build).
They are a compatibility check from one project, including legacy and
deliberate error cases. They do not count as a sample of applications.

- WABT validated all 18. All 25 exported functions take zero arguments.
  Nineteen have no result and six return i32.
- The reader rejected ten at the missing `run` export. It rejected the
  eight JavaScript fixtures earlier at a memory import. Only
  `js_function_javy_plugin_v2.wasm` has an export called `run`. Its
  type is `() → ()` and it delegates to a provider.
- In `wasm_api_v2.wasm` the guest reads input through imports. A byte
  bound on the input does not itself give a loop bound for a succession
  of arbitrary replies. A proof must establish which facts the host
  makes true about those replies.

Changing the name or accepting a different signature would solve only
part of the problem. The [runner](https://github.com/Shopify/function-runner/blob/0ac9485c18f2691844a6e5d76835a513d6f99fc5/src/engine.rs)
uses Wasmtime fuel with configured operator costs. Our proof charges
one for calling an import and excludes the work behind it. We have no
accounting theorem connecting those units or the charged provider work.
**Do not compare a Lorenz instruction number to that 11 million.**

## Repeat

Use the pinned runner checkout, WABT, Python 3.10+ and the Lean
toolchain. From the Lorenz root, point the script at the runner's
`tests/fixtures/build` directory.

```sh
python3 -B experiments/compiler/ceilings/fixtures.py "$runner/tests/fixtures/build"
```

[The script](fixtures.py) checks a digest of the complete sorted list
of names and bytes, reads signatures with WABT, then asks
[the Lean reader](ReadEntries.lean) for its first refusal on each file.
It never instantiates a fixture.

## What would justify further work?

First identify one operator with an actual admission decision. Obtain
the entry contract, the input facts known before execution and the
meter they use. Compare with the option they have today, including
[measuring representative carts](https://shopify.dev/docs/apps/build/functions/optimize-instruction-counts)
and dealing with a cutoff. Require a case where the proof would change
what they ship or admit.

Only then use development modules to choose one general improvement.
Before inspecting a separate sample, pin the selection, validation,
time limits, meter, input assumptions and decision rule. Aim for
20 distinct unmodified modules from at least five independent authors.
Count an acceptance only for the invoked entry, under the host's actual
limit. Report refusals, analysis time, slack, and any effects still
possible before a failure. Adoption is a separate observation.
