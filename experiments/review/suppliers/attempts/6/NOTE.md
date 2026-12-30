Both suppliers sum matching input payments and mark their positions. C uses
a 256-bit set. Lorenz uses a rolling bit set covering the next 31 positions.
On a miss it checks the prefix during the same scan, so distant duplicates
can take another scan but never produce another row. Both check each
deduction from the control and require a zero balance before lookup.

Both one-page Wasm guests passed 20,376 cases each against an independent
model, including all batch sizes, wraparound, malformed input, missing
limits, inadequate credit, refusal and randomized batches. I also tested
the Lorenz interpreter at gaps through 255. Lorenz met the booked prices
and certified the guest instruction ceiling for all 513 input lengths.
The compiled C run function has 134 opcodes outside loops, 137 at loop
depth one and 57 at depth two. Each loop makes at most one visit per
payment per entry, giving a conservative bound of 57*m*m + 137*m + 134.
