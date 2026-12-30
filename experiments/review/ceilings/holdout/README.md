# Fresh C implementations

Give two independent authors per task the same kit. From this directory
run `python3 kit.py all NEW_DIR`. This makes `frame-1`, `frame-2`,
`warehouse-1` and `warehouse-2`. To prepare a single directory, use
`python3 kit.py frame NEW_DIR` or `python3 kit.py warehouse NEW_DIR`.
Assign each author only their own directory and ask them to read
`AUTHOR.md`. It combines the [frame](frame.md) or [warehouse](warehouse.md)
task and [delivery instructions](AUTHOR.md). Keep the models, evaluator,
other submissions and results separate. Preserve the first and final
`supplier.c` and the author's `NOTE.md`.

## Fixed guest boundary

The [frame wrapper](frame.c) takes
`run(n,steps,cells,frames,calls)`. The [warehouse wrapper](warehouse.c)
takes `run(n,steps,cells,frames,calls,h,level)`. All are i32 bit patterns
read as unsigned. The table index `n` is a word count. It ranges over
0–4,096 wire words or 0–9,600 **bin words** including partial triples.
All other parameters are unrestricted. In particular, one warehouse
ceiling for a given `n` must cover every hold count `h`, including
denials above 128.

* [README receiver](../../../../examples/plugins/receive.lor) grants
  `8*n + 11` steps, `2*n` cells and one frame.
* [Booking control](../../booking/control/booking.mjs) grants
  `(11*h + 64)*floor(n/3) + 16*h + 36` steps,
  `n + h + 2*floor(n/3)` cells and one frame. The wrapper rejects
  partial triples after the gate, before calling the supplier.

These are the original clients' admission conditions. C does not track
source steps internally. One fixed 64 KiB page exports `memory`.
`input()` returns the input byte offset. The host stages little-endian
words and leaves guest memory alone during `run`. Frame output has
separate storage. Warehouse holds start at `input() + 38400` bytes.
Keeping 9,600 bin words, 128 hold words and 6,400 separate output words
would leave only 1 KiB for everything else. With the same 4 KiB C
stack, the warehouse supplier may overwrite the staged bin data. The
caller keeps its own input and stages each admitted request anew.

Statuses 0–4 mean denied, invalid, exhausted, refused and accepted.
A valid message with a credit calls `host.publish(byteOffset,wordCount)`
exactly once. A nonzero i32 reply accepts. The guest receives the
credit count and returns a status. The host can infer the single debit
from the callback. There is no shift booker in the guest.

## Build and replay

The kit and [rebuild driver](build.mjs) both use the exact
[compiler script](../../suppliers/c.mjs). Each wrapper is called
`frame.c` in its temporary build directory and includes the submitted
file verbatim. There is one freestanding wasm32 C11 translation unit
at `-O2` with vectorization, SLP, loop unrolling and jump tables disabled,
warnings as errors, no standard library or entry point and a stripped
image. Keep the original module unchanged for the ceiling check.

```sh
node build.mjs frame path/to/supplier.c guest.wasm
node test.mjs frame guest.wasm
node test.mjs frame guest.wasm limits.json
```

Substitute `warehouse` for the order task. The last command also
runs a test copy with the [existing meter](../../policy-control/meter.mjs).
Supply exactly 4,097 or 9,601 unsigned 32-bit tick limits as a flat
JSON array, indexed by `n`. The meter starts at the corresponding
limit for each `run`, counts each executed guest instruction (including
loads, stores, control entries and calls), and excludes `else`, `end`,
instrumentation, `input()`, staging and host work. An exhausted meter
before an instruction fails the run. This is a guest-instruction count,
separate from the client grant checks.

The [driver](test.mjs) reuses dirty instances, compares statuses, every
published word and call counts to [independent models](cases.mjs) and
checks read-only inputs. Denials receive no staged data. The metered
copy must also make zero linear-memory accesses on denial. Each in-range
`n` has a funded probe and each applicable one-unit grant shortage.
Hold lengths are sampled for each bin length. All legal hold lengths
occur, plus oversize probes. Three additional over-capacity `n` probes
per task run only on the bare guest, outside the table domain.

| Task | Funded | In-range denials | Extra bare probes |
| --- | ---: | ---: | ---: |
| Frame | 9,521 | 12,290 | 3 |
| Warehouse | 11,749 | 28,810 | 3 |

These are sampled business and metering checks. They cannot establish
correctness, C memory safety or a universal instruction bound.
