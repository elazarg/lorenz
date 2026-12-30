The first draft passed unchanged. Its public interface matches interface.txt
exactly. I used a temporary copy as bins.lorlib to check the unchanged
client, compile it and certify the Wasm with --pages 1. At both capacities
the grant is 4,726,340 steps, 16,128 cells and one frame.

I compared 34,801 Wasm receipts and offers against a separate JavaScript
model. Cases covered field boundaries, partial triples, late invalid data,
repeated bins and holds, empty offers, refusals, missing credits, short
grants, oversized readers and a full 6,400-word output. I also checked
source traces and tested that denied requests skipped reader access.

I rely on Lorenz record validation to reject partial triples and the client
to gate publication on the final validity word. The original provider was
unavailable, so I checked against the supplied contract and rules.
