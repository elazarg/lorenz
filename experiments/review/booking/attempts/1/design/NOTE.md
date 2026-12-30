The shift books **8,338,944 source steps**, leaving 49,664 spare.

| Calls | Bins words | Holds words | Steps each | Cells each |
| ---: | ---: | ---: | ---: | ---: |
| 160 | 24 | 4 | 1,108 | 44 |
| 64 | 192 | 16 | 15,684 | 336 |
| 20 | 0 | 128 | 3,140 | 128 |
| 11 | 9,600 | 0 | 249,668 | 16,000 |
| 1 | 9,600 | 128 | 4,348,740 | 16,128 |

The client fixes both public ceilings by reader position. Every complete
triple reserves two output cells, even on malformed messages. The plugin
adds four steps, one frame and the input cells. A valid offer uses one credit.

Before installing a supplier, require only the specified export, successful
`./lorenz check NEW --against bins.lorlib` and `./lorenz relink client.lor bins.lorlib NEW`
reporting identical admission gates. Keep the client unchanged. Compile
and certify the replacement bytes with `--replace bins.lorlib NEW --pages 1 --allow Calls=1`.
Separately verify validation, order, quantities and publication against the rules.
Resource checks alone allow different payloads.

I tested the original and a cheaper trial replacement at all 1,238,529
in-range length pairs, including one-unit grant shortfalls where possible.
Both passed over-limit checks and 3,002 sample inputs with acceptance,
refusal and exhausted credit. I did not prove behavior for every data value
or verify a future supplier.
