# Shift booking

At the five maxima in table order the grants cost 1,060, 15,588, 2,596,
249,636 and 4,348,196 steps each. Multiplying by the request counts gives
**8,313,344 steps**, leaving 75,264. Each call needs one frame and
respectively 44, 336, 128, 16,000 or 16,128 cells.

The client pins both the pass price and scratch width. The price allows
10 steps per bin–hold comparison, 78 per complete bin, 20 per hold and 32
fixed, above this body's inferred 8, 55, 12 and 17. Dispatch adds four.
A partial bin still occupies input cells but buys no scratch or scan work.

Keep the original interface as the baseline. Require a replacement to
pass `check NEW --against bins.lorlib` and `relink client.lor bins.lorlib NEW`.
Compile and certify the proposed bytes with `--replace bins.lorlib NEW --pages 1`.
Also require independent evidence of the warehouse behavior. Resource
checks alone cannot establish it. Use `--same` when applicable or review
the new algorithm and test it against the rules before installation.

I certified this build, tested the admission boundary at every allowed
length pair, and checked representative and randomized messages including
refusals. A cheaper inferred price for the same body passed `--same`.
I did not prove the warehouse semantics for every input or verify a future supplier.
