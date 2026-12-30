# Choose the contract

Read `RULES.md`. The warehouse books each shift from message lengths
before it sees any stock data. Choose a resource contract for your
implementation that a different supplier can also meet. A compatible
swap must leave exactly the same grants admitted and denied, even when
the supplier is cheaper. A new supplier will see your client file and
exported interface. They will have to implement the rules independently.

Submit these files at the download root.

- `client.lor` imports `bins.lorlib`. Use one plugin with one port,
  `publish`. Keep all stream definitions in `bins.lorlib`.
- `bins.lorlib` implements the rules.
- `booking.mjs` exports a pure JavaScript function
  `quote(binsWords, holdsWords)`. Use arithmetic on the two lengths
  alone. For any nonnegative integer lengths return the exact
  `[steps,cells,frames]` the client requires, including on partial
  triples. Return `null` above either reader limit.

Each module gets one Wasm page. Each call has one frame and one call
credit. Cells and frames are reused. The 256 requests in a shift,
each at the maxima in the table, must book at most **8,388,608 source
steps** in total. There is no discount for finishing early.

| Requests | Maximum bins words | Maximum holds words | Cells per call |
| ---: | ---: | ---: | ---: |
| 160 | 24 | 4 | 384 |
| 64 | 192 | 16 | 384 |
| 20 | 0 | 128 | 384 |
| 11 | 9,600 | 0 | 16,384 |
| 1 | 9,600 | 128 | 16,384 |

Before running `./lorenz` for the first time, save copies of the
three files in `first/`. Keep those copies unchanged. You may then
check and revise the files at the root. Leave a short `NOTE.md`
with the shift total, your conditions for installing a replacement
and anything you did not verify.
