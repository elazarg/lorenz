The shift books **8,381,440 source steps**, leaving 7,168. The pinned client
charges the pass ceiling plus four steps and reserves two output cells per
complete triple. Every request uses one frame and at most one publication.

| Requests | Steps each | Cells each |
| ---: | ---: | ---: |
| 160 | 1,060 | 44 |
| 64 | 16,068 | 336 |
| 20 | 3,140 | 128 |
| 11 | 217,668 | 16,000 |
| 1 | 4,726,340 | 16,128 |

Keep the client and quote unchanged. Require only the stated export,
`check NEW --against bins.lorlib`, and `relink client.lor bins.lorlib NEW`
reporting identical admission gates. Compile and certify the exact bytes
with `--replace bins.lorlib NEW --pages 1 --allow Calls=1`. Require matching
validation and offers separately, using `--same` when supported or an
independent correctness review and tests against the warehouse rules.

I checked the compiled gate at the quote and one unit below each positive
grant for all 1,238,529 in-range length pairs, plus over-limit denials.
A cheaper alternative passed relinking and one-page certification. Both
implementations matched a reference on 3,485 cases including maximum
output, refusal and no credit. I did not prove behavior for all word values.
