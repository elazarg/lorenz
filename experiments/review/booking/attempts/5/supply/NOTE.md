The first draft passed unchanged. Its public interface matches `interface.txt`
byte for byte. I used a temporary copy as `bins.lorlib` to compile and certify
the unchanged client with one Wasm page and one call. The original provider
was unavailable, so I could only test relinking against my copy.

I checked source traces and compared 10,136 Wasm calls with a JavaScript
reference, including full capacity, repeated keys, invalid and incomplete
records, empty offers, refusal, exhausted credit and each admission gate.
Denied calls used readers that rejected any element access.

I rely on the record reader to reject partial triples and the client to
withhold scratch output on failure. Checking reserved <= onHand <= 65535
also bounds reserved.
