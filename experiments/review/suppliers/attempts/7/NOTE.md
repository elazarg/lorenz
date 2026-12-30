Both suppliers cache the first payee and update its total directly. Lorenz
updates row zero and scans the batch for each other key, emitting its sum
only at its first occurrence. C accumulates the first total locally and
searches the remaining output rows. Both have quadratic worst-case time
and constant extra space. Each payment must be positive and fit the
unspent control before subtraction. Success requires zero left over.

The Lorenz checker accepted the booked prices and widths. The one-page
guest's certified instruction bounds fit at all 513 input lengths. The C
build also uses one page. I checked its generated loops by inspection,
without a machine-checked instruction bound.

Both Wasm modules matched an independent map-based reference on 27,056
cases, including short exhaustive inputs, all batch sizes through 256,
unsigned extremes, wrapped totals, incomplete pairs, repeated keys,
budget denial, low or missing limits, credit exhaustion and refusal.
I checked status, lookup order, offers, published words and input integrity.
