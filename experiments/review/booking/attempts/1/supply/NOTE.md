The first draft passed unchanged. Its public interface matches interface.txt exactly.
I tested the supplied client with a temporary copy of swap.lorlib as bins.lorlib,
compiled it and certified it for one Wasm page. The full request takes
4,348,740 source steps, 16,128 cells, one frame and one call credit.

I compared 32,790 Wasm receipts and sink attempts against a Node reference,
including empty and partial inputs, repeated keys, invalid fields, full capacity,
insufficient grants, zero credits and refusal. Five additional checks used
unreadable inputs to verify denial before staging.

I rely on Lorenz's record check for partial triples and the client's publication
gate to suppress all output on failure. The original provider was unavailable,
so I could only check replacement against my local copy.
