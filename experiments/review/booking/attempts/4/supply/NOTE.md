The first draft passed unchanged. Its public interface matches `interface.txt` exactly.
The record reader rejects partial triples. Checking reserved against onHand also
bounds reserved to 65,535 and makes subtraction safe. The client handles
admission, credits and publication.

I used a temporary copy of the replacement as `bins.lorlib` to check relinking
and certify the unchanged client with `--pages 1`. At capacity the quote is
3,972,164 steps, 16,128 cells and one frame. The original provider was unavailable,
so I could not check replacement against it directly.

I compared 17,989 Wasm invocations with a JavaScript reference, including repeated
keys, invalid and partial records, empty output, boundary values, full capacity,
oversize inputs, short grants, no credit and refusal. Payloads, statuses, call
counts and credit balances matched.
