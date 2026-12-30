# Shift booking

The 256 calls reserve **8,331,264 source steps**, leaving 57,344 spare.
Each call uses one frame and one call credit.

| Requests | Bins words | Holds words | Steps per call | Cells per call |
| ---: | ---: | ---: | ---: | ---: |
| 160 | 24 | 4 | 1,188 | 44 |
| 64 | 192 | 16 | 15,428 | 336 |
| 20 | 0 | 128 | 4,164 | 128 |
| 11 | 9,600 | 0 | 281,668 | 16,000 |
| 1 | 9,600 | 128 | 3,972,164 | 16,128 |

I moved some allowance from the nested scan to each bin so a supplier
can validate bins in a separate pass. The client pins both work and
width. Partial triples count only complete rows for those prices and
still occupy all their input cells.

# Replacement

Keep the client fixed. Require the same sole export and signature,
`./lorenz check NEW --against bins.lorlib`, and identical admission gates
from `./lorenz relink client.lor bins.lorlib NEW`. Compile and certify the
actual bytes with `--replace bins.lorlib NEW --pages 1 --allow Calls=1`.
Require separate evidence of correct validation and publication, using
`--same` when supported or reviewing and testing the new implementation.

I checked Wasm admission at every legal length pair and one unit below
each positive threshold. A cheaper two-pass variant relinked with identical
gates. Both passed reference tests including full capacity, invalid data,
empty offers and refusal. I did not prove behavior for every stock value.
