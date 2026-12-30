# Order stock for a warehouse

Implement the following function.

```c
static u32 restock(u32 *bins, u32 rows, const u32 *holds, u32 h, u32 level);
```

`bins` holds 0–3,200 triples of SKU, stock on hand and reserved stock.
The wrapper rejects partial triples. The separate list `holds` contains
0–128 blocked SKUs. Both lists can repeat keys in any order. Every SKU
in either list must be in 1–65,535. Counts and `level` must be in
0–65,535. Reserved stock cannot exceed stock on hand. Any invalid
field invalidates the whole input, even when no order would result.

For each unblocked bin whose available stock (on hand minus reserved)
is strictly below `level`, output its SKU and the quantity needed to
reach `level`. Preserve bin order and repeats. With `bins = 3,4,1,5,2,2`,
`holds = 3` and `level = 5`, output `5,5` and return 1.

Return the **number of orders**. Write the resulting pairs consecutively
starting at `bins[0]`. This is the same buffer as the input. You may use
its `3*rows` words as scratch, so take care to read any needed values
before overwriting them. Only the first `h` hold words are accessible,
all read-only. Return `INVALID_COUNT` for invalid input. In that case
the contents of the bin buffer are ignored.

For local tests, `input()` returns the byte offset of the bins in
`memory`. Holds start 38,400 bytes later, independent of message size.
Stage little-endian words, then call
`run(3*rows, steps, cells, frames, calls, h, level)`. Restage the input
before another call.
