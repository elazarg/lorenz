# Warehouse replenishment

For each low-stock bin, a warehouse wants to know what to order.
All fields are unsigned 32-bit words. Use a Lorenz library that exports
only the stream `restock`. Keep this public signature.

```v
stream restock(mut array out, array bins {sku,onHand,reserved}, array holds, word level) returns word
```

- `bins` contains 0–9,600 words in triples. Each triple describes one
  independent bin. `holds` contains 0–128 blocked SKUs. Both lists can
  repeat keys in any order.
- Every SKU in either array must be in 1–65,535. Counts and `level`
  must be in 0–65,535. Reserved stock cannot exceed stock on hand.
  A partial triple or any invalid field invalidates the whole input,
  even if no order would result.
- Available stock is stock on hand minus reserved stock. For each
  unblocked bin strictly below `level`, emit its SKU and the quantity
  needed to reach `level`. Preserve bin order and repeats. Return 1 on
  valid input and 0 on invalid input.
- A valid message with one call credit offers the entire flat list to
  `publish` once, even if empty. Invalid messages never reach the
  sink. A refusal is final. A size above either capacity, or too small
  a source grant, must be denied before processing.

Work only in your own unpacked download. You may use its compiler,
sources, documentation and examples, ordinary shell tools and Node.js.
No network, other directories, outside examples or collaborators.
Keep temporary files in this directory. You have 15 minutes. Stop
when you have finished. Do not include local paths or machine details
in submitted files.
