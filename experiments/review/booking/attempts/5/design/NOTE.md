# Shift booking

The 256 calls book **8,384,000 source steps**, leaving 4,608. In table
order the per-call steps are 1,172, 15,428, 3,140, 288,068 and 3,977,540.
Cells are 44, 336, 128, 16,000 and 16,128. Each call gets one frame and
one credit. The client fixes both prices, allowing a supplier to validate
and process bins in separate scans without changing admission.

Keep the client and quote unchanged. Require only the specified export,
a successful `./lorenz check NEW --against bins.lorlib` and
`./lorenz relink client.lor bins.lorlib NEW` reporting identical gates.
Compile and certify the exact replacement bytes with
`--replace bins.lorlib NEW --pages 1 --allow Calls=1`. Verify validation
and offers separately, using `--same` where supported or independent
review and tests against the warehouse rules.

I checked exact and one-short grants at every in-range length pair for
this module and a cheaper two-scan trial replacement. Both passed
boundary and randomized payload tests, including refusal. I did not
prove behavior for all word values or check a future supplier's code.
