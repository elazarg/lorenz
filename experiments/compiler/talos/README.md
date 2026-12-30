# Replay single-pass and chained plugins in Talos and WABT

From the Lorenz root, use the repository's Lean toolchain, Python 3.10+,
Node and WABT. This run used Lean 4.37.1, Node 22.22.1 and WABT 1.0.36.
The WABT trace reader depends on the flat listing and trace format.
The [CI check](../../../.github/workflows/check.yml) runs the short
warehouse comparison on Ubuntu 24.04. That subset also works with
WABT 1.0.34.

```sh
lake build lorenz
experiment=experiments/compiler/talos
scratch=$(mktemp -d)
python3 -B "$experiment/runtime.py" "$scratch/runtime"
LEAN_PATH="$scratch/runtime" LEAN_NUM_THREADS=1 python3 -u -B "$experiment/run.py" --lorenz .lake/build/bin/lorenz
```

Only the last command is needed for another replay. Append `--batch-only`
for the 42 batch requests with each policy provider, `--lookup-only` for 108 typed lookup calls,
`--ports-only` for 84 named-port
calls, `--packed-only` for the 42 single-port packed calls,
`--byte-input-only` for the 84 calls with byte readers and word output,
`--owners-only` for the 426 single-owner calls or `--extend-only` for the
352 two-owner calls. The setup script
fetches eleven Lean files from [Talos 33d92eb2, 21 November 2026](https://github.com/cajal-technologies/talos/tree/33d92eb2ce0c90786dfc58ee9e590e3c74079024).
It checks each SHA256 before use and builds the execution slice in the
scratch directory. For offline setup append `--source PATH` pointing to that
revision's `interpreter/` directory. Talos is [AGPL-3.0](https://github.com/cajal-technologies/talos/blob/33d92eb2ce0c90786dfc58ee9e590e3c74079024/LICENSE).
No Talos source or dependency enters the Lorenz build.

Upstream pins Lean and Mathlib 4.36.0. The executable subset uses only
Lean Init. In `Semantics.lean` the script omits the big-step evaluator
and general initializers. The original binaries use no tables, data or start
function. A chain exports one immutable i32 global initialized by a literal,
which Talos loads through `Module.initialStore`. In `SmallStep.lean` the
script retains the executable transitions, initialization and bounded
runner verbatim, omitting the relational proof development. This experiment
does not check the upstream proofs.

## Distinguish admission from validation

The [warehouse replay](warehouse.py) is a separate short run. From the
same checkout with `scratch` set as above, use

```sh
LEAN_PATH="$scratch/runtime" LEAN_NUM_THREADS=1 python3 -u -B experiments/compiler/talos/warehouse.py
```

It checks the exact [two modules](../../../Proofs/BookingBytes.lean)
from the fourth supplier handoff. For each binary, 100 denials run with
no initialized reader words. The valid lengths include incomplete triples
and both limits. Five calls exceed a length limit, including requests
for 2³²−1 words. Nine funded calls exercise a late invalid field, an
empty offer, missing credits, acceptance and refusal.

| First failed test | Operations | Operand stack | Control depth |
| --- | ---: | ---: | ---: |
| Length | 22 | 3 | 1 |
| Steps | 46 | 5 | 1 |
| Cells | 58 | 5 | 1 |
| Frames | 61 | 5 | 1 |

The two guests agree on these costs. Talos and WABT also agree on the
operation counts, memory accesses, local state and
attempted calls for each image. A late validation failure can leave
[different private data](../../../Proofs/Booking.lean) across images.
The 218 calls here are separate from the main run below.

## One worker, three guest modules

After setting up the runtime, replay the [payment worker](../../review/batch/README.md)
from the repository root with

```sh
LEAN_PATH="$scratch/runtime" LEAN_NUM_THREADS=1 python3 -u -B experiments/compiler/talos/run.py --lorenz .lake/build/bin/lorenz --batch-only
```

The runner starts [the Node comparison](../../review/batch/check.mjs)
with `--replay` and repeats it with `--fast`, `--rows` and `--slots`. Its ordinary
JavaScript model predicts charges, queries,
packets, external offers and the retained audit. The optional second
argument to `openBatch`, a capture object initialized to `{}`,
collects copies of the worker's compiled images and each raw guest offer.
One JSON stream carries the synthetic inputs, checked receipts and those
images to Python. The runner certifies the captured bytes again.

With each provider the 42 requests reach the decoder 41 times, the allowance checker 32
times and the owner 18 times. One oversized request stops at the host.
To share interpreter startup, the runner groups calls by stage. At each
handoff it takes the payload and remaining credit count from the agreed
execution of Talos, WABT and the Python meter. The owner receives only
the report, logical grant and destination length after its transport
grants. The runner then reconstructs offers and audits in request order
from the owner packets, checking every destination length used earlier.

The first request starts with an empty audit. Its eleven bytes produce
payments to 624485, 31 and 624485 in that order. Two policy queries
produce the report `[624485,256,4,31,3,17]`.

| Captured guest | Input elements | Credits spent | Guest operations / request ceiling |
| --- | ---: | ---: | ---: |
| Byte decoder | 11 | 1 | 642 / 687 |
| Original allowance | 6 | 3 | 1,209 / 2,234 |
| Fast allowance | 6 | 3 | 1,013 / 2,090 |
| Record allowance | 6 | 3 | 994 / 1,267 |
| Two-slot allowance | 6 | 3 | 655 / 1,317 |
| Fresh `appendAll` up to 4,096 words | 6 | 1 | 500 / 500 |

One refusal writes a nine-word candidate ending in 99. The right arm
replaces its first eight words with `[2,3,62,12,14,0,2,2]`. The final
word stays in scratch at byte 16,416. Only the footer reaches the host,
which declines it without contacting the external sink. Other cases
cover short grants at each stage, exhausted shared credits, retries,
missing policy entries, compaction, exact fill and overflow.

Two additional policy calls exercise a write to the second total,
a repeated third payee and a shorter request on the same instance.
The independent model predicts which pending totals may be read or
changed before either policy lookup or publication.

The external replay covers synchronous Boolean replies. Run the ordinary
Node comparison for callback exceptions, its 128 generated requests and
the 256-key stress case that exceeds the Talos step cap. Each guest has
its own certificate. The orchestration and host work remain outside them.

## Typed lookups between passes

Each build makes 27 calls to [allowance](../../../examples/plugins/allowance.lor).
For the batch `[501,2500,733,1200,501,700]` and total 4,400, the first
helper combines the two payments to 501. The wrapper queries 501 then 733
and fills the third word of each retained row in place. With limits
3,500 and 1,200 the consumer publishes `[501,3200,300,733,1200,0]`.
The six-word quote allows five calls and 1,101 source steps. Its twelve
intermediate words can hold at most four complete records. This batch
spends three credits.

| Selected guest on that batch | Credits spent | Status | Operations |
| --- | ---: | ---: | ---: |
| No credit | 0 | 2 | 921 |
| Out of credit after the first query | 1 | 2 | 952 |
| Missing second key | 2 | 5 | 970 |
| Both replies received, no credit for publication | 2 | 2 | 1,205 |
| First limit zero, second present | 2 | 1 | 1,193 |
| Both limits sufficient, offer accepted | 3 | 4 | 1,209 |

The accepted call takes 1,233 operations on the reference build. Both
builds make 32 loads and 14 stores. Tests include zero, `2^31` and
`2^32-1`, invalid totals, an overflowing sum and each short grant.
At the 512-word input limit the replay checks denial one step short.
A full successful batch exceeds the Talos step cap.

A temporary [window](../../../examples/plugins/window.lor) variant runs
23 calls per build. It reads the second word of a pair and replaces the
first, then removes duplicates and tries `primary` before `backup`.
At six input words, requesting two words allows three calls and 573
selected guest operations. Requesting four allows four calls and 950
operations. The wrapper rejects an odd word count or a third pair
before querying the host.

A third fixture has four cases per build. It repeats a key and stores
each reply over the key itself. On success a third helper reads a second
input and reuses the first buffer. The full path reaches its certified
ceiling of 511 operations.

Talos and WABT use the actual unsigned key to read a fixed snapshot.
The import returns two i32 values, the value and a presence bit.
Talos checks that each query has spent one credit by the time it reaches
the host and each hit writes the reply to the prepared address.
WABT counts the wrapper instructions separately. Malformed
rows cost 12 visits. A valid shape costs 18 plus 31 per hit, with an
additional 5 on exhaustion before a query or 23 on a miss. The replay
assumes synchronous replies and excludes host exceptions.

## Ordered publication attempts

Both builds of [alarm-fallback](../../../examples/plugins/alarm-fallback.lor)
offer `[0,1,3]` to `primary` then `backup`. With no credit the selected
guest runs 425 operations and returns status 2 without an offer.
After one refusal with one credit it also returns 2, but spends that
credit and runs 433 operations. Acceptance at the first port takes 429
operations. Reaching both ports takes 437. All four paths make the
same ten loads and five stores, including the two alarm position updates.

The harness also compiles a packed [decoder](../../../examples/plugins/receive.lor)
with three ports, `local`, `mirror` and `archive`. Each build checks 16
alarm and 26 decoder calls covering every first acceptance, all refusals,
zero through one spare credit, short grants and invalid input. An empty
offer still consumes credit and remains distinct from no offer.

Talos records the import and reply at each host transition. WABT uses
one reporting function per port. Both compare the payload at each attempt
with the first one. Node binds callbacks in reverse registration order.
The replay covers synchronous Boolean replies. The [host tests](../../../tests/plugin_ports_host.py)
check exceptions separately.

## Packed bytes

Both compiler modes replay two one-page modules with `--packed`.
Talos and WABT use unsigned byte loads, byte stores and byte counts
for publication. Scalar arguments retain all 32 bits.

The [path filter](../../../examples/plugins/paths32.lor) reserves
32,768 bytes each for input and scratch. Its 14 calls per build
include empty input, an empty name, a missing final NUL, high bytes,
short grants, no credit and host refusal. The 23-byte batch first
drops `drop.txt`, then writes two matching names over its scratch.
The reference takes 1,100 operations and the selected guest takes
967. Both make 23 loads and 23 stores. A 32,768-byte request one
step short and an overlong request both exit before memory access.
The full successful scan exceeds the Talos step cap.

For a short test of the last byte, the harness gives the
[interleaver](../../../examples/plugins/interleave-lengths.lor)
capacities of 65,530 and 2. Two visits publish `[0,255,254,3]`
at addresses 65,532 through 65,535 and reach the certified ceiling
of 154 operations in both modes. The seven calls per build also
check credit, refusal, each short grant and excess length on the
smaller reader.

## Byte input and word output

`--byte-input` reserves one byte per reader element and rounds the end
of all reservations up to a multiple of four. Scratch loads, stores and
publication use little-endian 32-bit words. The host receives a byte
offset and a word count. All three examples fit one 64 KiB page.

| Request | Calls per build | Steps / cells | Loads / stores | Baseline ops / ceiling | Selected ops / ceiling |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Decode](../../../examples/plugins/unvarint.lor), 10 bytes | 15 | 433 / 20 | 10 / 4 | 585 / 639 | 575 / 629 |
| [Histogram](../../../examples/plugins/byte-histogram.lor), 259 bytes | 10 | 3,886 / 515 | 518 / 515 | 15,280 / 15,280 | 14,762 / 14,762 |
| [Interleave](../../../examples/plugins/interleave-lengths.lor), two attempts | 17 | 21 / 9 | 4 / 4 | 162 / 162 | 162 / 162 |

The decoder writes `[0,1,624485,4294967295]` at byte 13,104. It rejects
truncated, overlong and overflowing groups, leaving completed words
private. The histogram zeroes 256 bins at byte 64,512 and counts 257
occurrences of key 255 in the last word of the page. Each update reads
the live pending word and writes it back at the same address. For
both clients a full input one step short and an input one byte over
capacity return before any memory access. Full successful scans exceed
the Talos step cap.

The interleaver fixture uses capacities `(65515,2)` and ports `local`
and `mirror`. It reads bytes 0, 65,515, 1 and 65,516 in that order.
Three bytes of padding filled with `0xA5` survive every call. Both
ports see `[0,255,254,3]` at byte 65,520 when the first refuses and
another credit is available. After repeated calls on the same Node
instance, an empty second reader must produce an empty offer even
though the previous four words remain in memory.

## Two-owner extensions

The [typed evaluator](../../../tests/OwnerExtend.lean) receives both
arrays and checks that the source allocation and destination prefix
survive. The guest gets one reader containing only the source.
After the four transport grants it receives logical fuel, space and
depth, then the destination length and any procedure arguments.
With `--resume 4`, source spare, destination length and destination
spare replace the single length. The [branch model](../../../tests/owner_extend.py)
predicts the suffix and all eight footer words of each `extend-v1` packet.

Both builds use `--upto 8`. The table gives call counts per build and
measured costs when all three source words qualify and the destination
grows. Each request reaches its certified guest ceiling with three loads
and eleven stores. The transport grant also includes a frame and a credit.

| Procedure | Entry | Calls | Transport steps / cells | Guest ops, reference / selected |
| --- | --- | ---: | ---: | ---: |
| [appendAll](../../../lib/append.lorlib) | Fresh | 34 | 179 / 14 | 443 / 431 |
| appendAll | Resumed | 38 | 205 / 14 | 524 / 514 |
| [filterAppend](../../../examples/owners/extend.lorlib) | Fresh | 48 | 219 / 14 | 483 / 480 |
| filterAppend | Resumed | 56 | 245 / 14 | 564 / 563 |

On destination `[1,2]` and source `[7,8,9]`, fresh `appendAll` with
30 logical steps, 11 cells and two frames returns the right arm. Its
footer `[2,2,30,5,7,0,2,2]` overwrites the speculative suffix. At 12
cells the reservation succeeds but the same fuel runs out. The three
candidate words remain private in scratch. With 40 steps the left arm publishes
the suffix and footer `[7,8,9,1,5,40,0,12,2,2,2]`.

On resumption, four spare cells held by the source still leave the
destination short at 11 cells. Moving those four cells to the destination
allows the append without growth. The selected guest uses 295 operations
on that path. The filter also tests rejecting five qualifying words and
accepting exactly four. Width and reservation refusals both use tag 2.

The [owner loader](../../../tools/owner.mjs) separately checks selected
packets through a host refusal, an accepted right arm and a resumed
append. Changing the retained destination to `[4294967295,0]` preserves
the guest packet and changes the host's reconstructed result.

## Single-owner procedures

The harness compiles each [owning procedure](../../../docs/Owners.md)
with `--owner` and `--upto 257` in both reference and selected modes.
The [typed evaluator](../../review/owners/Run.lean) runs separately
against the repository's existing Lean build. Its result determines
the expected data, tag, capacity, peak and refund for each resource.

### Appends

The `append-v1` format puts eight receipt words before the initialized
suffix. Each guest ceiling below is attained on the first request.
Transport grants in the table use a one-word input, one frame and
one publication credit.

| Procedure | Calls per build | Transport steps / cells | Guest ops, reference / selected |
| --- | ---: | ---: | ---: |
| [Direct append](../../../examples/log/direct.lorlib) | 20 | 132 / 13 | 320 / 297 |
| [Buffered append](../../../examples/log/buffered.lorlib) | 20 | 144 / 13 | 332 / 309 |
| [Preallocate](../../review/owners/cases.lorlib) | 16 | 79 / 9 | 171 / 170 |
| [Append pair](../../review/owners/cases.lorlib) | 25 | 182 / 11 | 346 / 345 |

With 20 logical steps, four cells and two frames, `appendPair` on
`[1]` with arguments 11 and 17 returns `[2,2,20,2,4,1,2,2,11]`.
The right tag records an incomplete pair. The first append survived,
so the host can reconstruct `[1,11]` at capacity two. Net work was
18 steps. A 19-step grant still fails the peak. Increasing the cell
grant to seven enables the second append, which now needs 22 steps.

Short transport grants return status 0 before the procedure runs.
An insufficient logical grant returns status 1. With a funded partial
return but zero credits the guest writes the receipt privately and
returns status 2. A host refusal returns status 3 and spends one credit
on that same receipt. Acceptance returns status 4.

The ordinary Node loader gets the real input. For raw append replays
the harness fills all 257 input slots with unrelated words and seeds
16 scratch words at byte 1,028. Replacing the host prefix `[1]` by
`[4294967295]` and changing guest memory must preserve every recorded
machine observation. All eight append guests contain zero loads. The raw
Node instance retains previous scratch writes between calls.

### Rewrites

The two [scan procedures](../../review/owners/cases.lorlib) use
`rewrite-v1`. They publish the entire initialized result followed by
eight words giving tag, capacity and step, cell and frame peak/refund
pairs. The [independent model](../../../tests/owner_transform.py)
checks the evaluator's result and predicts the scratch writes even if
the procedure runs out of logical resources.

| Procedure | Calls per build | Transport steps / cells at length n | Guest ops, reference / selected |
| --- | ---: | ---: | ---: |
| `insort_right` | 41 | `21*n+156` / `2*n+9` | `41*n+341` / `41*n+340` |
| `encodeFrom` | 25 | `15*n+65` / `2*n+8` | `35*n+165` / `35*n+163` |

Inserting zero into either `[0,1]` or `[1,2]` has the same transport
grant of 198 steps, 13 cells, one frame and one credit. With seven
logical cells and two frames, the first insertion takes 44 logical
steps. The second takes 50 because of an extra exchange. At 44 or 49
it writes `[0,1,2]` privately, leaves the footer untouched and makes no
host call. At 50 it publishes and reaches 422 selected guest operations.

At 11 logical steps and six cells the second insertion returns the
original pair with the right footer `[2,2,11,3,3,0,1,1]`. The resize
failed. The host can accept this return or refuse it, spending one
credit either way. With two logical frames, increasing the grant
from six cells to seven enables the resize and the 11 steps fall short.

Starting from one, `encodeFrom` sends differences `[2,2,4]` for
`[3,5,9]` and `[4294967295,4294967295,1]` for `[0,4294967295,0]` with
identical grants. Empty input still needs credit for the footer.
Both scans read each input word once after admission. Both reach
their guest bounds on 257 words, then process one word with stale
input and scratch left behind in the raw Node instance.

### Frame reservations

The [framer](../../../examples/owners/frame.lorlib) allows 4,096 wire
words. The [small fixture](../../review/owners/cases.lorlib) allows
eight. Each gets 33 calls per build with the same 257-word input
limit. The [reservation model](../../../tests/owner_stream.py) checks
the typed result before encoding it for `rewrite-v2`. Both wrappers
charge `18*n+179` transport steps, `3*n+10` cells and one frame.
At three input words this gives 233 steps and 19 cells, independent
of the logical grants below.

| Logical steps / cells / frames on `[42,0,7]` | Result | Selected ops | Loads / stores |
| --- | --- | ---: | ---: |
| 93 / 10 / 2 | Retain input after two refusals | 445 | 3 / 14 |
| 93 / 11 / 2 | Retry exceeds step grant | 333 | 3 / 6 |
| 130 / 11 / 2 | Retry succeeds | 453 | 3 / 14 |
| 93 / 12 / 2 | First attempt succeeds | 362 | 3 / 14 |

All four requests write the candidate `[42,0,0,7,0,1]` once.
Success appends an eight-word footer. Logical denial leaves only
the private candidate. On retention, the guest overwrites the start
of scratch and offers exactly `[6,3,93,5,6,2,2,2]`. The tag 6 tells
the host to keep the original right-hand owner. No second read or
copy of the input is needed. The refund of five steps leaves a net
debit of 88, but an 88-step grant still fails the peak. Cases include
zero credits, refusal, renewed credit and short transport grants
that must stop before the first memory access.

Three zeros produce eight wire words. With one additional nonzero
word, only the larger cap accepts the nine-word wire. At 257 zeros,
the larger framer retries and reaches its reference and selected
ceilings of 12,686 and 12,171 operations. The small fixture overwrites
the first eight of 516 speculative words and publishes only those
eight. The next requests reuse the same instance with one input word
and then empty input, testing both empty retention and a fresh
two-word frame.

## Frame decoding

Compile and certify [receive.lor](../../../examples/plugins/receive.lor)
and its `--replace` variant before constructing the inputs. Both builds
reserve `8*n + 11` steps, `2*n` cells and one frame at input length `n`.
The same target caps allow one page, 151,599 operations and one host call.
On `42,0,0,7,0,1` both send `[42,0,7]`. The original executes 226 operations
and the replacement executes 234, even though its certified maximum falls
from 151,599 to 143,407 for the reference builds. The selected builds
use 203 and 215 operations on this input, with maxima of 135,215 and
127,023. Both selected modules occupy 307 bytes.

Each build gets 16 calls. These cover every status, zero, one and multiple
credits, short budgets, unsigned words and an empty publication distinct
from no attempt. A malformed 4,096-word input must finish its scan after
writing one scratch word. A 4,097-word frame must fail the length gate
without a load or store.

## Payouts with two readers

[The uniform client](../../../examples/plugins/payout.lor) and
[the length-specific client](../../../examples/plugins/payout-lengths.lor)
each run with the original and replacement providers. Let `b` be the
batch length, `p` the policy length and `n = max(b,p)`. The clients use
the following grants, including four steps for publication.

| Client | Steps | Cells | Steps and cells for lengths (2,4) |
| --- | --- | --- | --- |
| Uniform | `31*n*n + 37*n + 31` | `b+p+n` | 675 and 10 |
| Length-specific | `21*b*b + 10*b*p + 37*b + 31` | `2*b+p` | 269 and 8 |

Each of these four builds gets 30 calls. The first 16 batches come from
[the reader tests](../../../tests/plugin_readers.py), including a shorter
policy following a longer one, duplicate payees and a match at the last
pair in a full policy. Extra cases deny each gate, exhaust credit or refuse
publication. At lengths (2,4), grants of (269,10) and (675,8) each isolate
one gate. Only the length-specific client admits those grants. Either
reader at 513 words must fail admission without touching memory.

On the first batch, both providers send `[501,3200,733,1200]`. The
replacement stops searching when it recognizes the repeated payee.
It performs 25 loads instead of 32. Both perform four stores.

| Client | Original operations | Replacement operations |
| --- | ---: | ---: |
| Uniform | 1,083 | 895 |
| Length-specific | 1,091 | 903 |

## A decoder feeding a payout

[The chained client](../../../examples/plugins/framed-payout.lor) uses
a wrapper and two private functions. The wrapper takes two external
lengths and admits the entire request before either helper runs.
For a wire of length `n` and a policy of length `p`, all four combinations
of decoder and payout providers require `21*n*n + 10*n*p + 45*n + 40`
steps, `3*n+p` cells and one source frame. The two helpers run in sequence
with the wrapper suspended, for a peak of two guest activations. The fourth
build uses two independent `--replace` options.

The first case has lengths (8,4), a grant of 2,064 steps and 28 cells,
and control total 4,400. The wire begins at byte 0 and policy at 2,048.
The decoder writes six words at 4,096 and returns the pair `(1,6)`.
The payout receives length 6, reads the decoded batch and policy,
then attempts publication of `[501,3200,733,1200]` at byte 6,144.
All builds perform ten stores. The selected ceiling below applies to
this pair of input lengths before the wire has been decoded.

| Decoder | Payout | Loads | Reference ops | Selected ops | Selected ceiling |
| --- | --- | ---: | ---: | ---: | ---: |
| Original | Original | 40 | 1,382 | 1,343 | 3,842 |
| Original | Replacement | 33 | 1,194 | 1,136 | 3,838 |
| Replacement | Original | 40 | 1,406 | 1,369 | 3,826 |
| Replacement | Replacement | 33 | 1,218 | 1,162 | 3,822 |

Each build gets 27 requests. They include the same 16 payout batches,
a one-unit shortfall at each budget gate, no credit, a refusal, four
malformed wires and both reader limits exceeded separately.
An invalid policy reaches the second helper. A truncated `[8,0]`
returns `(0,1)` from the first helper, so only one private call executes
and the policy stays unread. A length or budget denial executes no
private calls. Every in-range request checks the length-specific
operation ceiling for the exact submitted bytes.

## Two one-page pipelines

[Delta round-trip](../../../examples/plugins/delta-roundtrip.lor) gives
each pass its own word parameter for the previous sample. For `n` readings
the grant is `20*n + 12` steps and `3*n` cells. The first helper stores
differences at byte 21,844 and the second stores restored readings at
43,688. With equal starting values the original words survive unsigned
wraparound. With input `[9,8,3,4]` and starting values 2 and 5, the first
helper leaves `[7,4294967295,4294967291,1]` and returns `(1,4)`. The
consumer sends `[12,11,6,7]`. The helper parameters finish at 4 and 7.
The wrapper still holds 2 and 5. Empty input leaves both copies unchanged.

Each build gets 11 calls. Every accepted publication reaches its
`60*n + 82` guest operation ceiling. The replay uses short admitted
inputs and separately denies a 5,462-word request before any staging.

[Top k](../../../examples/plugins/topk.lor) selects up to 512 unsigned
readings, then sorts the retained prefix in descending order. For
`[8,3,9,4]` and a request for three, the producer scans the input
32 times to find the threshold 4. It fills three bins with 4, then
replaces the first two at bytes 16,384 and 16,388. The consumer receives
`[8,9,4]` with length 3 and publishes `[9,8,4]` at byte 32,768. The
probe checks each replacement against the producer's live count. After
handoff the same region becomes a read-only prefix of the returned length.

| Four input words | Reference operations | Selected operations | Loads | Stores |
| --- | ---: | ---: | ---: | ---: |
| Delta round-trip | 322 | 322 | 8 | 8 |
| Top three | 4,383 | 4,228 | 146 | 8 |

Top k reserves two buffers of up to `min(n,512)` words when pricing the
request. The selected four-word ceiling is 4,579 guest operations.
The [pinned control](../../topk/README.md#pricing-only-real-samples)
reserves both buffers at 512 and allows 6,579,617 operations. Each build
gets 13 calls, covering duplicate maxima, a tied threshold, zero, empty
input, a request for 512 and invalid requests of 513 and 2³²−1. Invalid
requests return `(0,0)` without loading memory or calling the consumer.
Both pipelines check all three budget denials, the length gate, exhausted
credit and publication refusal.

## Pricing a handoff by a word argument

[Top k by count](../../../examples/plugins/topk-count.lor) takes a count.
[Window](../../../examples/plugins/window.lor) takes a start and a count.
For both clients, the replay computes the intermediate bound as
`min(n,512,count)` and checks `price --words` and `certify --quote-json`
against the same request. These measurements use the selected builds.

| Input | Word arguments | Steps / cells | Publication | Guest ops | Ceiling with these words | Ceiling for any words |
| --- | --- | --- | --- | ---: | ---: | ---: |
| Top k `[8,3,9,4]` | `3` | 3,775 / 10 | `[9,8,4]` | 4,232 | 4,369 | 4,587 |
| Window `[4,2,1,2,5]` | `1,3` | 234 / 11 | `[2,1]` | 400 | 623 | 1,057 |

Changing just the count to four on the same module denies both requests
before any helper call or memory access. At 3,868 steps and 12 cells
top k sends `[9,8,4,3]`. At 318 steps and 13 cells window sends
`[2,1,5]`. Swapping the original window arguments to `3,1` sends `[2]`.
For each row, certification accepts the exact guest ceiling and rejects
both one operation less and the original ceiling with the larger count.

Each build gets 11 top-k calls and 20 window calls. These include
one-unit shortfalls in steps, cells and frames, exhausted credit and
refusal. The replay checks each denial against its gate's operation
bound. A valid empty window publishes `[]`. An out-of-range window
returns `(0,0)` from the producer and skips the consumer.

## Pricing scans by input length

The window producer reserves `10*min(n,512) + 2*min(n,511) + 31` steps.
The [fixed charge](../../../Lorenz/Stream/ScanCost.lean) includes the
first test, leaving at most 511 more. The replay evaluates both minima.
The [compiled gate](../../../Lorenz/Plugin/Gate.lean) uses one comparison
to select `12*n + 31` below 512 or 6,173 from 512 onward.
For inputs of lengths 511, 512 and 513 the replay requests just the
last word. The whole pipeline needs 6,198, 6,208 and 6,208 steps
respectively. Each exact grant sends the last word. With one step
less, the guest denies the request before the first load.

The [standalone reverse scan](../../../examples/plugins/recent.lor)
uses `for x in reverse history limit count` without a literal cap. It reserves `11*n + 15` steps and `2*n` cells,
including publication. On `[7,9,43,4294967295,3]` with count 3 the
selected guest takes 160 operations to send `[3,4294967295,43]`. The
same grant covers counts of zero and 2³²−1. At 5,658 steps the maximal
count reverses all 513 words of a longer input. At 5,657 steps the
guest denies the request before the first load.

Each build gets 12 calls. The selected guest reserves `32*n + 64`
operations using the reader length. The full scans at 0, 5 and 513
words attain their ceilings of 64, 224 and 16,480 operations. For ten
words, certification accepts a limit of 384 and rejects 383. The
module-wide limit is 131,136 operations at the 4,096-word capacity.

## Sharing prices across six passes

[Cascade](../../../examples/plugins/cascade.lor) takes a sensor history
and six arguments. For `[2,30,3,7,20,6,4294967295,9,31,7]` and
`--words 10,10,10,2,10,4`, both builds need 6,070 steps, 30 cells and
one frame. The wrapper saves the five width bounds `[10,10,10,10,4]`
before testing the step grant. It prices each scan at its input bound.
The first four passes reserve 125, 155, 207 and 267 steps respectively.
After the step check it saves the largest remaining sum of adjacent
widths at each handoff, in reverse order, `[14,20,20,20]`.

Talos and WABT check the saved values on every denial. An oversized
input returns in six operations with every price slot still zero.
A request one step short takes 116 operations and leaves the four
pair slots zero. Computing those pairs before the test takes 158
operations. The certified step-denial ceiling falls from 178 to 136.
A request one cell or one frame short saves all nine values and
takes 164 or 167 operations respectively. None of these denials
reads memory.

At the exact grant the first price slot receives the actual output
length after each handoff. The helpers reverse the ten readings, drop
one missing reading, compute eight adjacent means, retain two rises of
at least two units, select both and publish `[13,8]` in descending order.
The two engines agree on all five returned pairs, the helper arguments,
110 loads and 34 stores, including the replacement of a pending bin.

| Build | Module bytes | Guest operations | Ceiling with these words | Ceiling for any words |
| --- | ---: | ---: | ---: | ---: |
| Reference | 1,958 | 4,718 | 79,942 | 82,300 |
| Selected | 1,905 | 4,329 | 10,692 | 13,050 |

Each build runs 15 requests. The [sensor cases](../../../tests/plugin_cascade.py)
include a higher threshold, shorter scans, empty input and an invalid
result count. The latter stops before the sixth pass. The replay also
checks saturation at 65,535 and reuses the same buffers after a refusal.

The host and Python meter check assignment order and which locals each
price reads. An expression can use the wrong in-scope parameter and
still pass those checks. Lorenz certification checks the expression
against the source, including that parameter choice.

## Indexed reads

The 15 [gather](../../../examples/plugins/gather.lor) requests and four
nested [follow cases](../../../tests/plugin_lookup.py) specify the
expected reader and word index of each load. For each `local.tee`,
Talos checks that the index remains on the stack and is copied
to the designated local. WABT and Talos compare all these slot/value
pairs with the expected selectors, including misses.

- Gathering indexes `[2,0,1,2]` from `[8,0,4294967295]` takes eight loads
  and four stores. After shortening the table to `[9]`, a request for
  index 1 reads only the index at byte 16,384. The stale word at byte 4
  stays unread. Indexes 2³⁰, 2³¹ and 2³²−1 also miss before conversion
  to byte offsets. At full capacity, index 4,095 succeeds and index 4,096 misses.
- In `follow`, the requests `[3,4294967295,0]` and table `[2,10,20]`
  produce selectors `[4,0,2]`. The first miss rolls back one emission.
  Adding one to the next request wraps to zero and the nested lookup
  reuses the selector local. The guest loads byte addresses
  `[0,4,128,136]` and exits the loop before the third request.
  The other admitted case misses in the inner lookup and sends `[7,42]`.

## Counting timestamps in inclusive intervals

[Ranges](../../../examples/plugins/ranges.lor) checks the order of the
timestamps, then zips the lower and upper bounds. Each pair calls
[`closed_interval_count`](../../../lib/search.lorlib), which calls both
binary searches. The compiler inlines these calls. Both builds emit
one Wasm function with one possible call to the publisher. The reference
permits 32 rounds. The selected build limits each search to 13 rounds
for a 4,096-word table and 14 rounds for a 16,000-word table.
The replay counts matches by direct comparison and independently
predicts every midpoint read by each binary search.

For `t` timestamps, `l` lower bounds and `h` upper bounds, let
`q = min(l,h)`. The grant is `10*t + q*(8*bits(t) + 36) + 16` steps,
`t+l+h+q` cells and one frame. The search cost uses the bit length
of the timestamp count, even when the query arrays are longer. For
one interval the grant rises from 146 to 164 steps as the table grows
from seven to eight words. On a publication attempt, validation uses
seven of the ten steps reserved per timestamp.

| Lengths (t, l, h) | Steps / cells | Publication | Loads / stores | Selected ops / ceiling |
| --- | --- | --- | --- | --- |
| 8, 6, 6 | 504 / 26 | `[2,3,6,0,3,2]` | 57 / 6 | 2,251 / 6,870 |
| 1, 4, 4 | 202 / 13 | `[1,0,1,1]` | 17 / 4 | 826 / 4,536 |
| 4,096, 1, 1 | 41,116 / 4,099 | `[2]` | 4,123 / 1 | 83,063 / 83,145 |

The reference ceilings for these requests are 15,762, 10,464 and
84,627 respectively. The full-table query takes 83,068 operations
in that build. Each build gets 20 requests. The first row includes duplicate endpoints
at zero and 2³²−1 and a reversed interval. The last queries `[0,0]` in
a full table with two copies of each value. For each row certification
accepts the exact guest ceiling and rejects one operation less.

An empty table gives zero for each interval. A decreasing timestamp
stops validation, but the guest still writes one result per complete
pair. For `[0,7,1,8,9]` the two private results are `[0,2]`. This
request and both mismatches in endpoint counts leave the credit intact.
Exceeding any reader limit or falling short on steps, cells or frames
returns before the first memory access.

[Compact ranges](../../../examples/plugins/ranges-compact.lor) runs the
same searches with room for 16,000 timestamps and 128 intervals in one
page. The three inputs start at bytes 0, 64,000 and 64,512. Scratch starts
at byte 65,024. Each build gets 21 requests, including one that fills
the page. Its 15,999 zeros and final 255 give 15,999 matches for each
of 127 intervals `[0,1]` and one for `[254,255]`. The last result lands at
byte 65,532. With 178,960 steps and 16,384 cells both builds execute
19,839 loads and 128 stores. The reference runs 467,969 operations
under a 650,252 ceiling. The selected build runs 466,694 under a
470,540 ceiling. The next request searches for 255 in the single
timestamp `[0]` and returns zero despite the stale suffix.

Each reader is tested one word over its own limit with full grants.
Both 129-word endpoint cases still fit under the maximum of 16,000.
All three denials take 32 operations with operand peak three, one
control label and no loads or stores.

## Packing the counts into a telemetry report

[Telemetry](../../../examples/plugins/telemetry.lor) uses the same
searches on up to 15,744 timestamps and 128 intervals. A second pass
reads the private counts and emits each as two byte values, high byte
first. For `q` intervals this adds `9*q + 5` steps and `2*q` cells to
the ranges grant. The two outputs coexist while the packet is written.

Each build gets 21 requests. At capacity, the grant is 177,557 steps
and 16,384 cells. The three inputs start at bytes 0, 62,976
and 63,488. The replay checks all 128 counts at bytes 64,000 through
64,508 and all 256 packet words at bytes 64,512 through 65,532.
Counts of 255, 256, 257 and 15,744 start the packet with
`[0,255,1,0,1,1,61,128]`. The last interval covers just the final
timestamp. The next request uses one timestamp and returns `[0,0]`
despite stale data in all five regions.

An empty valid batch publishes an empty packet. A decreasing table or
unpaired endpoint can leave private counts but skips the encoder.
The replay varies credit and host acknowledgement, checks each short
grant and exceeds each external capacity separately.

Two further requests per build use a [five-pass client](../../../tests/plugin_routes.py)
with capacities `(2,5,1,8,3)`. Each pass copies a different external
reader. The fifth pass sets the odd buffer width to three, placing the
buffers at bytes 76 and 88. A fourth word for the last reader must stop
execution before any pass runs.

## Zip and merge

[Interleave](../../../examples/plugins/interleave.lor), its
[length-specific client](../../../examples/plugins/interleave-lengths.lor)
and [merge](../../../examples/plugins/merge.lor) run the same asymmetric,
empty, tied and unsigned inputs. A [separate traversal](../../../tests/plugin_traversal.py)
predicts each load and output word. Both reference and selected builds
give these results for `[1,4]` and `[2,4,7]`.

| Client | Output | Loads | Stores | Guest operations | Request ceiling |
| --- | --- | ---: | ---: | ---: | ---: |
| Interleave, uniform | `[1,2,4,4]` | 4 | 4 | 136 | 136 |
| Interleave, length-specific | `[1,2,4,4]` | 4 | 4 | 146 | 146 |
| Merge | `[1,2,4,4,7]` | 8 | 5 | 269 | 284 |

For lengths (2,3), the uniform grant is 25 steps and 11 cells.
Charging for the two complete pairs takes 19 steps and 9 cells.
Only the length-specific client admits grants (19,11) and (25,9).
Checking both minima costs ten extra guest instructions. With lengths
(4096,1), both clients read only the words at bytes 0 and 16,384.
They finish in 99 and 109 operations respectively, the same as at (1,4).
Merge drains either remaining tail. Unsorted inputs `[2,1]` and `[2,0]`
make the left tie rule observable in the output `[2,1,2,0]`.

Each build gets 18 calls per interleave client and 15 for merge,
including both over-limit positions and a shortfall in each admission grant.
A denial makes zero memory accesses. With no call credit the output is
written privately. A refusal logs the attempted payload and spends one credit.

## Updating pending output

[Histogram](../../../examples/plugins/histogram.lor) initializes one bin
per key, then counts keys that fall within the array. For `n` keys the
source price is `13*n + 10` steps and `2*n` cells. On `[0,0,0,3]` the guest
sends `[3,0,0,1]` and reaches the 293-operation ceiling with 12 loads
and eight stores. The 12 requests per build include empty input, large
unsigned misses, a shortfall at each gate and an 8,193-word request.
The last request fails the 8,192-word length gate before any memory
access. Admitted examples use at most four keys.

The [guarded update](../../../tests/plugin_update.py) commits 7, writes 11
and 13, rolls back and appends 17. Only index 1 remains pending.
The guest can read and replace 17 at byte 20, sending `[7,19,1]` in
115 operations. A second rollback leaves `[7,1,13]` in memory and sends
only `[7,1]`. Index 0 is committed. Index 2 addresses the discarded
word 13. Both miss without a scratch load, as do 3, 2³⁰+1 and 2³²−1.
Each build gets 17 calls, including both rollback decisions, denials,
exhausted credit and a refusal.

Talos and WABT prefill eight scratch words with `0xfeedface` on each
request. The second Node instance starts with the same pattern and
retains previous writes between calls. Talos recovers the count local
from the guest's publication arguments. On each update it checks
`mark ≤ index < count` and requires that this call has written the
entire counted prefix. The loaded value must match the most recent
store to the word. A replacement must write back to the same live
address. Every other store appends at the current count.

## A word cap on the final packet

[Alarms](../../../examples/plugins/alarms.lor) has a wrapper and one
helper. It takes `floor` and `slots` as words. The wrapper reserves
`29*n + 3874` steps and `n + min(slots,256)` cells, then calls the helper
directly. The packet starts at byte 64,512. The cap changes the cell
grant. The guest ceiling remains `69*n + 7793` in the selected build
and `69*n + 9839` in the reference.

On `[1,5,4,7,4294967295]` with floor 5, four slots give `[0,1,3,4]`.
The selected guest takes 514 operations, including three updates.
Three slots give the overflow report `[1,3]` in 244 operations with
just one scan. Raising the slot count at the old cell grant denies
before the first load. Zero and one slots are invalid even when the
helper has already written a private flag.

Each build gets 21 calls. With 255 hits and 256 slots, the last update
stores position 254 at byte 65,532. At 16,128 samples and 64 slots
the runner checks the exact quote and denies each short grant without
reading inputs. Both builds also exercise exhausted credit and refusal.

## Histogram or repeated scans

[Frequencies](../../../examples/plugins/frequencies.lor) builds a private
histogram at byte 32,768 and gathers answers at byte 65,024.
[Rescan](../../../examples/plugins/frequencies-scan.lor) visits every
event for every query and writes directly at byte 32,768. Each build
gets 24 calls per client. An invalid query blocks publication in both.
The gather skips its output word. The rescan still writes its count.

The following selected requests query zero three times among 64 events.
The runner checks the source charges, guest counts and request ceilings.

| Client and events | Source steps / cells used | Guest ops / ceiling |
| --- | --- | --- |
| Histogram, zeros or distinct | 869 / 134 | 4,059 / 4,059 |
| Rescan, all zero | 1,767 / 70 | 4,406 / 4,412 |
| Rescan, 0 through 63 | 1,011 / 70 | 3,650 / 4,412 |

With 8,064 events and 128 queries the histogram needs 105,619 steps
and 16,384 cells. The rescan needs 9,291,273 steps and 8,320 cells.
Giving each client 105,619 steps and 8,320 cells denies both requests
before memory access. The runner checks both full-length ceilings
through certification. Admitted calls use up to 64 events, including
a separate 128-query run that fills the histogram client's output region.

## Gather then frame

[Gather-frame](../../../examples/plugins/gather-frame.lor) runs 11
requests per build. The two-reader producer gathers indexes `[1,2,1]`
from `[10,0,7]`, returns `(1,3)` and leaves `[0,7,0]` at byte 32,768.
The unary consumer sends `[0,0,7,0,0,0,1]` at byte 49,152. The selected
build takes 344 operations, nine loads and ten stores.

After shortening the table to `[9]`, indexes `[0,1,0]` retain two
valid hits. The stale entry at index 1 stays unread. The producer
returns `(0,2)`, so the consumer never runs. Empty selections succeed
and send the two-word terminator `[0,1]`.

## Reusing scratch across three passes

[Return payout](../../../examples/plugins/return-payout.lor) and
[framed histogram](../../../examples/plugins/framed-histogram.lor) decode
the wire, compute a report, then frame it for one publication. The first
and third helpers write at the same address. The middle helper writes in
a separate region. All three run under one wrapper, with at most two
guest activations live. The first request in each selected build gives
the following measurements.

| Client | Input lengths | Steps / cells | Scratch addresses in bytes | Loads / stores | Guest ops / request ceiling |
| --- | --- | --- | --- | --- | --- |
| Return payout | 8, 4 | 2,157 / 38 | 4,096 → 8,200 → 4,096 | 44 / 16 | 1,512 / 4,199 |
| Framed histogram | 7 | 249 / 30 | 16,380 → 49,148 → 16,380 | 22 / 19 | 692 / 1,064 |

The reference builds use 1,559 operations under a ceiling of 4,257
and 727 under 1,106 respectively, with the same loads and stores.

The payout uses the same first batch as above. The wrapper receives
`(1,6)`, then `(1,4)`, and offers `[501,3200,733,1200,0,1]`.
Lowering the first cap by one changes the second pair to `(0,4)`.
The four provisional words remain private and the last helper never runs.
Another case groups eight words into two and publishes four, leaving a
stale suffix in the shared region. The histogram decodes `[2,0,2,9]`,
allocates four bins and updates three times before framing `[1,0,2,0]`.

Each build gets 17 payout calls and 13 histogram calls. Both clients
accept the empty frame and offer `[0,1]`. Both reject malformed wires
at capacity and deny oversized readers before staging. The tests vary
each admission gate, exhaust credit, refuse a publication and check
certification at the first request's operation ceiling and one below.

## Counted loops

[Unpack](../../../examples/plugins/unpack-repeat.lor) decodes count and
value pairs. [Varint](../../../examples/plugins/varint.lor) writes unsigned
LEB128 bytes. Each source has two compiled implementations. These are the
results for four input words. The request ceiling applies to every
four-word input, including those producing longer outputs.

| Source and implementation | Module bytes | Guest operations | Request ceiling |
| --- | ---: | ---: | ---: |
| Unpack, `--baseline` | 331 | 303 | 959 |
| Unpack, fused countdown | 319 | 266 | 774 |
| Varint, unrolled default | 443 | 327 | 549 |
| Varint, `--min bytes` | 308 | 372 | 657 |

Both unpack builds admit `[2,7,3,42]` at 177 steps, 20 cells and one
frame. Both send `[7,7,42,42,42]`. The fused loop uses `local.tee` to
save each decremented counter. Talos and WABT observe `[1,0,2,1,0]`.
Each build gets 14 requests. They include an unpaired count and a late
invalid count in `[3,0,9,7,1,3]`. Only the first three words are loaded
in the latter case. Three zeros remain private.

Both varint builds admit `[0,1,624485,4294967295]` at 287 steps, 24 cells
and one frame. Both send `[0,1,229,142,38,255,255,255,255,15]`.
The default has four copies of the shift and the compact build has one.
Each gets 11 requests covering every change of encoded length at
7, 14, 21 and 28 bits. Four maximal words attain each request ceiling
exactly. Four zeros take 197 operations in either build.

All four implementations replay an empty input, a length above capacity,
a shortfall at each admission gate, exhausted credit and a refused
publication. The runner checks each in-range length's source price and
guest ceiling. Certification must accept a request cap equal to the
four-word ceiling and reject a cap one operation lower.

## What the 2,742 calls check

The script runs 1,163 calls on the reference builds and repeats them on
the selected builds. Another 50 calls compare the counted loops,
364 replay the worker with its four policy images and two exercise
the two-slot policy directly.
Each `trace --wasm` uses the actual file handed to the other engines.
For every in-range request the Python meter enforces the guest ceiling
certified for those reader lengths. The counted top-k, window, cascade,
alarms and typed lookup requests also use supplied word arguments for pricing.

- Node executes the original binaries and reports status, attempted payload
  and credits. The [Python meter](../../../tests/plugin_meter.py) executes
  WABT's validated disassembly. Outside the owner cases Lorenz `trace`
  checks the same outcome and path costs on every row, using `--bytes`
  above the CLI's CSV limit.
  A second Node instance runs all owners and chains, named ports, both
  byte input layouts, both interleave clients, merge, both ranges clients, histogram,
  rescan, guarded update, unpack and varint directly. It records the port,
  address and count at each publication and the key and reply at each
  lookup. The harness compares every memory page after each return
  with the initial memory, staged inputs
  and stores observed by Talos and WABT.
- Talos reads the unchanged disassembly with its [strict decoder](https://github.com/cajal-technologies/talos/blob/33d92eb2ce0c90786dfc58ee9e590e3c74079024/interpreter/Interpreter/Wasm/Decoder/Wat.lean#L3439-L3444).
  Its host reads live memory and returns the requested acknowledgement.
  Charge the explicit [return](https://github.com/cajal-technologies/talos/blob/33d92eb2ce0c90786dfc58ee9e590e3c74079024/interpreter/Interpreter/Wasm/SmallStep.lean#L1060-L1064)
  and [host call](https://github.com/cajal-technologies/talos/blob/33d92eb2ce0c90786dfc58ee9e590e3c74079024/interpreter/Interpreter/Wasm/SmallStep.lean#L1199-L1218)
  once each. Talos executes all [private calls](https://github.com/cajal-technologies/talos/blob/33d92eb2ce0c90786dfc58ee9e590e3c74079024/interpreter/Interpreter/Wasm/SmallStep.lean#L1266-L1289)
  itself, including the multi-result [return to the wrapper](https://github.com/cajal-technologies/talos/blob/33d92eb2ce0c90786dfc58ee9e590e3c74079024/interpreter/Interpreter/Wasm/SmallStep.lean#L250-L266).
  The probe charges one operation for each direct call. Label exits
  and implicit function ends are free.
- WABT `wasm-interp` runs a temporary copy with input data, a reporting
  host and neutral `i64.const`/`drop` markers before original opcodes. Count
  marker visits because WABT lowers branches to internal jumps. Read operand
  height before each marker, subtracting local slots in all active frames.
  Markers encode the active label depth. Back edges resume inside loops.
  Before the first marker in each helper, `local.get`, `i32.eqz` and `drop`
  expose argument values in the trace without changing the guest stack.
  The wrapper's own `local.set` and `i32.eqz` expose both returned words.

Node reuses one instance per binary. Except for `append-v1`, Talos and
WABT stage the same reader prefixes and stale suffixes for admitted calls.
Denied calls receive their declared lengths with no staged input words.

Talos, WABT and the Python meter must agree on status, attempted payload,
ordered queries, ports and replies, operations, operand and control peaks,
and ordered load and store addresses. Talos and WABT also compare every
store value, the read and write counts per helper, both words returned by
every producer, and the final parameter and local slots of each executed
function. For multiple readers the
last temporary must hold the maximum length even on denial. Each read
must fall inside an initialized prefix. Helpers can read their assigned
external readers, the previous helper's retained prefix and their own
pending words during updates. Every pass starts with an empty logical
output even when reusing a physical region.
Each store must extend its own scratch prefix by one element or overwrite
an existing element. Talos checks the inputs and both scratch regions
again at return. Its safety stop is 310,000 transitions per call,
raised to 750,000 for unequal capacities to cover the full page.
The two external replays share WABT's disassembly step. Counts exclude
input staging and host work.

To replay another plugin, call `check(*build(folder, source), cases)`
with a list of `Case` values. Give one vector per reader and list
the four grants before any word parameters. For named ports give `route`
as a dictionary of Boolean replies in source order. For typed lookups
give `table` as a dictionary of unsigned keys and values, and `queries`
as the expected tuple of `(key, value)` pairs with `None` for a miss.
The harness selects `run` or `runN`. Pass `("--packed",)` as the third argument of `build` for
`runBytes` or `runBytesN`, or `("--byte-input",)` for `runByteIn` or `runByteInN`.
Each reader starts after the full capacities of all earlier
readers, even when their staged prefixes are short. Optional
`reads`, `stores`, `scratch` and `tees` expectations check ordered load
addresses, store count, final scratch contents and `local.tee` slots and values.
For updates in any pass, use `pending=True` with expected `reads`,
`writes` and final scratch or intermediate contents. Each write gives
an absolute byte address and stored value.
For chains, `intermediate` specifies the first helper's words after any lookup writes
and `handoff` lists each reached producer's validity flag and retained
length in order, for example `[1,6,0,4]`. Use
`helper_words` for the final word parameters of each executed helper.
