Both suppliers subtract each positive amount from the control without
underflow. Each new payee gets one scan to sum matches and mark positions.
C uses a 256-bit set. Lorenz slides a 32-bit set with the outer scan. For
an unmarked position it checks the prefix for an earlier occurrence, so
even duplicates farther than 31 records away are emitted only once.
Both implementations take quadratic time in the worst case.

The final Lorenz prices fit the booking. For m payments the group body
costs at most 30m² + 51m + 16, leaving 2(m − 1)² steps to spare.
I checked the certified guest bounds at all 513 input lengths and reviewed
the C Wasm loops against the instruction limit. Both guests fit one page.

Both Wasm guests matched a reference calculation on 11,973 cases each,
including every size, distant repeats, extreme words, malformed batches,
wrapped totals, missing and low limits, grant shortages and refusals.
I also ran the Lorenz example and seven full-size source cases.
