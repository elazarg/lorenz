# Write two suppliers for the same payment client

Deliver `supplier.lorlib` and `supplier.c`. Use your assigned grouping
strategy in both. Work on the languages in the assigned order. Aim for
the best correct implementation you can fit. File order, whitespace,
comments and local variable names are your choice.

A host receives up to 512 unsigned 32-bit words plus a control total.
Each payment is a pair of payee and amount. All payee words are legal.
A batch is invalid if incomplete, any amount is zero, or its exact sum
differs from the control. A wrapped sum must never pass. Empty input
is valid exactly when the control is zero.

1. **Group.** Reject an invalid batch before any lookup. Otherwise emit
   one row `{payee,total,limit}` per distinct payee, in order of first
   occurrence. Add up all that payee's amounts. Initialize `limit` to
   zero. A payee can appear anywhere and any number of times.
2. **Host.** The fixed client asks for a limit for each row in order.
   It handles missing keys, credit exhaustion and interruption. It
   replaces the third field with the reply.
3. **Report.** If any total exceeds its limit, reject the entire report.
   Otherwise output each row in order with its third word replaced by
   `limit - total`. Empty input can publish an empty report. A rejected
   pass can leave any private output.

These are synthetic unsigned numbers. No money moves. For
`501,2500,733,1200,501,700` and control 4400, the two keys are 501 and
733. Limits of 3500 and 1200 yield `501,3200,300,733,1200,0`.

## Lorenz

Use the two exported signatures in `interface.txt`. The element order
and field names matter. Each stream returns nonzero on success and
zero on failure. A record reader rejects incomplete records automatically.
The fixed `client.lor` handles calls and publication. The client has
already booked the prices in `interface.txt`. Check your own prices
and try to fit those bounds. Use `steps infer` if convenient. Report
any excess honestly and keep the best correct implementation. The host
will independently try to prove the original rates and matching behavior.
You cannot see the original body. Do not change the client.

Before your first compiler invocation on the draft, copy it to
`first/supplier.lorlib`. You may then revise the final file. For local
testing, copy your latest `supplier.lorlib` to `allowance-rows.lorlib`.

```sh
./lorenz check supplier.lorlib
./lorenz interface supplier.lorlib
cp supplier.lorlib allowance-rows.lorlib
./lorenz compile client.lor sample.wasm --pages 1
./lorenz price client.lor 6
./lorenz run client.lor 501,2500,733,1200,501,700 9999999 65536 1 4 4400 --lookup 501=3500,733=1200
```

See `docs/PluginRows.md` for record scans and updates, `docs/Stream.md`
for pricing and local state, `docs/PluginScans.md` for bounded loops
and `docs/Plugins.md` for running a plugin. The loop index in
`for p at i in batch` counts complete records from zero.

## C

Write two functions for `frame.c`. Use the types already defined there.
The wrapper handles input shape, call credits, lookups and publication.
`n` here counts records, up to 256. There is no C library.

```c
static u32 group(const Payment *batch, u32 n, u32 control, Row *out);
static u32 report(Row *rows, u32 n);
```

`group` returns the number of rows or `INVALID_COUNT`. The input is
read-only. Only the first `n` output slots are available. `report`
overwrites the limit fields with the remaining balances and returns
1 on success or 0 on failure. Only touch those `n` supplied rows.
Keep all mutable state local to the call. No imports, includes,
other exports, allocation, recursion or inline assembly. Local arrays
must fit the 4 KiB stack. Write ordinary bounded C11 code.

Before the first build of your draft, copy it to `first/supplier.c`.
Run `node build.mjs` to build `sample-c.wasm`. You may test locally.
Use the fixed wrapper unchanged.

## Limits and delivery

Each module gets one fixed 64 KiB Wasm page. At `m` complete payments
the host allows up to `192*m*m + 512*m + 512` guest instructions.
The guest limit covers all stages including callbacks up to the import
boundary. Host work is separate. Favor correctness over tuning.

Leave a short `NOTE.md` with the algorithm you used, what you tested
and any known limitations. Omit machine details, absolute paths and
personal identifiers. Work only in your assigned directory. No network,
other checkouts, other suppliers or outside help.
