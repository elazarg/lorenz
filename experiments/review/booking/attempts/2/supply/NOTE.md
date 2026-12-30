The first draft passed unchanged. The exported interface matches
`interface.txt` byte for byte. I checked the unchanged client with a
temporary copy of the replacement as `bins.lorlib`, then compiled and
certified it with `--pages 1`. The original provider was unavailable.

I compared 7,095 Wasm calls with a JavaScript reference, including
boundary values, repeated SKUs, invalid or incomplete records, empty
offers, all 3,200 bins ordering with 128 holds, over-capacity inputs,
short grants, zero credits and refusal. I also checked source traces for
admission and rejection. At maximum lengths the client quotes 4,348,196
steps, 16,128 cells and one frame.

I rely on the record reader to reject partial triples and on the client
to publish only a valid result. The reservation check and the on-hand
limit together enforce the upper bound on reserved stock.
