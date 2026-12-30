Both suppliers subtract each positive payment from the remaining control after
checking it fits. This bounds every subtotal and requires a zero final balance.
They search existing rows in order, update a matching total or append on a miss,
then reject insufficient limits before publication. Search takes quadratic time
in the worst case and constant extra space.

Lorenz inferred 28m² + 47m + 18 grouping steps for m complete payments.
I pinned the booked 32m² + 47m + 18 rate to preserve the admission threshold.
The report matches its booked rate. Both widths match. The one-page Lorenz
guest passed instruction certification at all 513 allowed input lengths.

Both Wasm guests matched an independent reference on 14,125 cases each,
including all lengths, randomized batches, wraparound, maximum words, repeated
keys, exact and short grants, missing keys, interruptions and refusal.
For this C build I counted instructions by loop depth in run (107, 156, 19).
The four outer loops each run at most m times and the nested search at most
m times per payment. This is a manual bound for the tested binary.
