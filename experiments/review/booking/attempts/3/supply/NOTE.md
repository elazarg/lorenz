# Restock checks

The first draft passed unchanged. Its public signature and resource report
match `interface.txt` exactly. With a temporary copy as `bins.lorlib`, I
compiled and certified the unchanged client for one Wasm page. At both
capacities the client quotes 4,719,940 steps, 16,128 cells and one frame.

I checked source runs and compared 6,545 Wasm receipts and callback logs
against an independent Node.js calculation. Cases included duplicate and
blocked SKUs, partial records, invalid fields after valid orders, unsigned
boundaries, empty offers, refusal, zero credit, short grants, oversize
inputs and a full 6,400-word offer.

I rely on Lorenz's record reader to reject partial triples and on the
client to enforce admission and publication. The original provider was
unavailable for a direct replacement test.
