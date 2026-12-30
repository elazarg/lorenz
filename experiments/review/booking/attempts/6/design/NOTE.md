# Restock booking

The shift books **8,286,208 source steps**, leaving 102,400 spare.
In table order the per-call steps are 1,124, 15,684, 4,164, 243,268 and
4,343,364. The corresponding cell counts are 44, 336, 128, 16,000 and
16,128. Each call gets one frame and one call credit.

The library leaves headroom for alternative scans. The client fixes both
pass price and scratch width by reader position, so a cheaper provider
keeps the same gate. A partial row uses input cells but adds no output
space. The plugin adds four steps to the pass price.

Install only a sole-export `restock` provider that passes
`./lorenz check NEW --against bins.lorlib` and
`./lorenz relink client.lor bins.lorlib NEW` with identical gates.
Compile and certify its exact bytes against the unchanged client with
`--replace bins.lorlib NEW --pages 1 --allow Calls=1`. Require separate
validation of the warehouse rules and payloads. Use `--same` to verify
agreement where supported. Resource compatibility alone allows changed
behavior.

I checked the Wasm grant thresholds at all 1,238,529 in-range length
pairs for this build and a temporary cheaper implementation. Both passed
4,080 data cases each with four credit and host choices. I did not prove
payload correctness for every possible input.
