Both suppliers rescan the batch per payment. An earlier match skips the
payment. Otherwise the scan sums that payee's amounts in first-seen order.
Every amount must be positive and fit the remaining control, which must
end at zero. C validates first. Lorenz validates during grouping, so a
tentative subtotal can wrap only in private output that will be rejected.
The report checks each limit before subtracting. Worst-case time is
quadratic with constant extra state.

Both Lorenz prices and widths match interface.txt exactly. The checker
certified the one-page build and the guest bound at all 513 input lengths.
The C build fits one page. Counting its emitted assembly by loop depth
gives a conservative run estimate of 115 + 180(m+1) + 42(m+1)^2 instructions,
excluding host work. This is a manual estimate, without a C certificate.

Both Wasm guests passed 11,667 cases each against a separate reference
using exact sums. Tests covered the sample, all lengths, repeated and
distinct keys, unsigned extremes, invalid inputs, tight budgets, missing
keys, insufficient limits, interrupted lookups and refusal. Checks included
query order, publication, status and unchanged input.
