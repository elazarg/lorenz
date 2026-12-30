The first copy and submission are identical. The checker printed the exact
supplied interface. I used a temporary copy of the replacement as
`bins.lorlib` to compile and certify the unchanged client with one Wasm page.
The original provider was unavailable for comparison.

Source traces covered all five statuses, including zero work on short
step, cell and frame grants. I compared 38,781 Wasm calls with a JavaScript
model, checking the status, offered words, callback count and credits.
Cases included malformed triples, unsigned boundaries, repeated SKUs,
empty results, refusal, both capacity overruns and a full 6,400-word offer.

I relied on the record reader to reject partial triples and the client to
enforce capacity, grants and publication. Checking reserved stock against
validated on-hand stock also bounds it by 65,535.
