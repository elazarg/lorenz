# Two reservation orders

A successful booking reserves three records and two offsets. A ticket
owns the right to fill one reserved suffix. A batch keeps both tickets
together until the caller publishes or abandons the booking.

- `ticket.lorlib` publishes the width as `room`. The promise
  `ensures a.left.room >= n` holds when `claim` takes the left arm.
  Releasing a ticket leaves at least that much spare capacity.
- `batch.lorlib` names the two rooms `records` and `offsets`. Its `abandon`
  procedure promises both amounts as spare capacity on the returned arrays.
- `records-first.lorlib` and `offsets-first.lorlib` export the same batch
  operations. Both promise the original record and offset sequences on
  refusal. On success, `entries` and `positions` expose those sequences
  through the sealed batch. The individual tickets stay private.
- [`recover.lorlib`](recover.lorlib) proves a retry after a **complete**
  booking. `reopen` promises the left exit when `job.offsets >= 2`.
  Abandoning a completed booking always leaves that much room.
  `recover` preserves both initialized sequences on every reachable exit.
  The [postconditions guide](../../docs/Postconditions.md#proving-a-retry)
  explains how the nested result distinguishes this guarantee from
  failure of the original booking.

Run these from the repository root after `lake build lorenz`.

```sh
lorenz=.lake/build/bin/lorenz
b=examples/batch
"$lorenz" check "$b/records-first.lorlib" --against "$b/offsets-first.lorlib"
"$lorenz" check "$b/recover.lorlib"
"$lorenz" check "$b/publish.lor"
"$lorenz" explore "$b/retry.lor" 2
"$lorenz" relink "$b/retry.lor" "$b/offsets-first.lorlib" "$b/records-first.lorlib"
```

The last command should fail at five cells. The `retry.lor` client
also tries to write two offsets after a **failed** booking. It
abandons any complete booking first. Both arrays keep
their backing blocks after cancellation. The initialized words are
unchanged, but the amount of free storage changes the outcome
depending on which reservation succeeded first.

| Cells | Offsets first | Records first |
| ---: | --- | --- |
| 2–3 | `[]` | `[]` |
| 4 | `[42,42]` | `[42,42]` |
| 5–6 | `[42,42]` | `[]` |
| 7 and up | `[42,42]` | `[42,42]` |

At five cells two headers leave three free cells. Taking those three
for the records and then canceling leaves all three attached to the
empty records array. The index cannot grow. At four cells the records
reservation fails immediately and the two remaining cells are enough
for the index.

`early.lor` drops the records before retry. The same two offsets are then
guaranteed from three cells up with either provider.

```sh
"$lorenz" relink "$b/early.lor" "$b/records-first.lorlib" "$b/offsets-first.lorlib"
```

## Reopening a successful booking

[`recover.lor`](recover.lor) uses the guaranteed retry only after a
successful booking. The first command checks portable admission. The
second checks the concrete delivery claim with the other provider.
The last finds the minimum storage for a smaller draw.

```sh
"$lorenz" portable "$b/recover.lor"
"$lorenz" relink "$b/recover.lor" "$b/offsets-first.lorlib" "$b/records-first.lorlib"
"$lorenz" require "$b/recover.lor" 26 4 --drops - 42,42
```

Both providers satisfy the declared budget and delivery. The original
can deliver the same result with 26 steps and seven cells.
