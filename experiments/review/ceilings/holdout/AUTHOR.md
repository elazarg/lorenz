## Delivery

Write ordinary, bounded C11 in `supplier.c`. The fixed wrapper `frame.c`
defines `u32` (unsigned 32 bits) and `INVALID_COUNT`. It checks lengths
and grants, calls your function, then handles call credit and publication.
Invalid input never publishes. A valid result offers the whole output
once, even if empty, when a credit is available. Refusal is final.

In a test host, the import `host.publish(byteOffset, wordCount)`
reads the offer and returns nonzero to accept or zero to refuse.
With ample grants (for example, all ones in each 32-bit grant word)
`run` returns 1 for invalid input, 3 for refusal and 4 for acceptance.
It returns 0 on denial and 2 for a valid message without a credit.

Use only the supplied buffers and local variables. Keep local storage
within the 4 KiB stack on one 64 KiB WebAssembly page. No includes,
library calls, imports, extra exports, global state, dynamic allocation,
recursion, inline assembly or compiler directives. Keep the kit unchanged.
Favor correctness and straightforward code.

Before your first compilation, run `cp supplier.c first/supplier.c`.
Keep that copy untouched. Run `TMPDIR="$PWD" node build.mjs` to build
`sample-c.wasm` with clang for wasm32 at `-O2`. You can test locally
and revise `supplier.c`. Leave a short `NOTE.md` describing your solution,
tests and any limitations. Omit machine details, absolute paths and
personal identifiers.

Work only in your own assigned directory with the kit, ordinary shell
tools, clang and Node.js. No network, other checkouts or outside help.
