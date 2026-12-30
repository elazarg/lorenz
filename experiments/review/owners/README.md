# Return a live owner on fresh input

[Automatic compilation](../../../docs/Owners.md) now handles `preallocate`,
`appendPair`, `insort_right`, `encodeFrom`, `frame` and both log providers.
Use this evaluator as an independent
source reference. The frame experiment below also covers a stream
transformation and a retry.

The [driver](Run.lean) stages a dense array, calls an exported procedure
and returns the resulting owner. From the repository root, run

```sh
lake build lorenz
d=experiments/review/owners
lake env lean --run "$d/Run.lean" "$d/cases.lorlib" frame 42,0,7 93 10 2
python3 -B "$d/check.py"
```

After the command and library, supply the procedure, a list of words
(`-` for empty), steps, **total** cells, frames and any scalar arguments.
With just the library, send one request per line. Each request starts
with a new dense buffer. The driver accepts one returned array or a
choice of two arrays. It uses the same type-directed calls and gate
checker as a pool. The model excludes host I/O.

[Staging](../../../Lorenz/Owner.lean) costs `n+3` steps,
`n+1` cells and no frames. The call sees the remaining grant.
`total` gives the three peaks including staging. `work` gives the step
debit. `live` counts the owner and **all** capacity owned at return.
The caller must account for this storage after the call. `next` is the
first cell count that could change the reservation history for these
same inputs. A dash means all larger grants give the same result.
A checker limit is inconclusive even if there is ample source funding.

## A one-cell hole

The [small framer](cases.lorlib) tries to reserve a wire while a word
stores the count. If this fails it releases the word before retrying.
For `[42,0,7]` the wire is `[42,0,0,7,0,1]`. Allow two frames.

| Steps | Total cells | Result | Step peak | Step debit | Cells live | Refusals |
| ---: | ---: | --- | ---: | ---: | ---: | ---: |
| 93 | 6–10 | Right, original | 93 | 88 | 4 | 2 |
| 93 | 11 | Denied | 130 needed | — | — | — |
| 130 | 11 | Left, wire | 130 | 130 | 7 | 1 |
| 93 | 12 or more | Left, wire | 93 | 93 | 7 | 0 |

At 11 cells the retry can pay for the wire. It also has to run the
encoder again. At 12 cells the first attempt succeeds. With five or
fewer cells the initial owners and saved count cannot all coexist.

## Other observations

- `insort_right` on `[1,6]` with `4` returns the original at six cells.
  At seven cells it returns `[1,4,6]` with capacity four.
- `appendPair` on `[1]` with `8,9` can return right with `[1,8]`.
  The first append has already committed.
- `preallocate` can cancel a write and keep a larger allocation while
  preserving the input contents.

The [independent model](check.py) checks tags, capacity, contents,
staging, call and total charges, refusal counts and the next threshold.
It also probes insufficient grants, scalar arity, private names and the
evaluation limit. The driver is an experiment. Its working input must
fit the CLI array limit, and each new request starts without spare cells.

## The same call in WebAssembly

The [exported procedure](../../../examples/owners/frame.lorlib) allows
4,096 words on the wire. [Compile the procedure directly](../../../docs/Owners.md#retry-a-frame-reservation)
to receive the whole result. A replacement arrives with an eight-word
footer. A retained input needs only that footer. The compiler
can share a single measured pass across all attempts. The logical
grant still pays for each plan and write.

Use `python3 -B experiments/review/owners/compare.py` with `wasm2wat`
installed to compare both binaries on 32 identical input and procedure
grants, each with its own funded transport. The comparison reconstructs
the final owner from each report and checks both against the typed
evaluator. It counts guest operations, loads and stores. The fitted
per-word costs are observations over these samples. Only the certified
ceilings apply to every input. Host work is excluded.

The automatic build uses 1,806 bytes, one page and a ceiling of
188,765 guest operations for 4,096 input words. A smaller certified
ceiling need not mean fewer operations on a particular input. On a
4,096-word all-zero payload the automatic guest uses 188,632 operations
and writes tentative data. The hand-written guest detects the width
failure by counting zeros, uses 82,086 operations and writes five report
words. For 4,094 nonzero words and a successful first reservation the
automatic guest uses 118,984 operations and the hand-written one uses
168,070. Only the latter rereads the payload after a successful plan.

## A hand-written comparison

The [candidate implementation](../../../examples/owners/frame-target.lor)
is a hand-written stream compiled by the plugin compiler. One 665-byte
module counts zeros, decides which reservations would succeed and writes
the result for fresh inputs. It has a one-page deployment and a ceiling
of 221,410 guest operations. Its report gives the reservation history.
The automatic compiler returns the final owner and gate receipt.

Run the retry case from the repository root.

```sh
lake build
export LORENZ=.lake/build/bin/lorenz
src=examples/owners/frame-target.lor
dir=$(mktemp -d)
"$LORENZ" compile "$src" "$dir/frame.wasm" --lengths 3 --pages 1
node tools/plugin.mjs "$dir/frame.wasm" 42,0,7 162 16 1 1 130 11 2 --certify "$src"
lake env lean --run experiments/review/owners/Run.lean examples/owners/frame.lorlib frame 42,0,7 130 11 2
python3 -B experiments/review/owners/replay.py
```

There are two budgets.

* The first four numbers fund the stream and transport. For `n ≤ 4096`,
  allow `12*n + 126` steps, `3*n + 7` cells, one frame and one call.
* The final three are the grant for the procedure including staging.
  Vary these numbers to reproduce the table above. The simulator
  does not allocate the procedure's logical peak in Wasm memory.

The host receives `[2,6,130,130,11,42,0,0,7,0,1]`. The first five
words give the path, planned width, step peak, step debit and cell
peak. The header distinguishes four paths.

| Path | Reservation refusals | Returned owner |
| ---: | ---: | --- |
| 0 | 0 | Original, wire too wide |
| 1 | 2 | Original, insufficient room |
| 2 | 1 | Wire after retry |
| 3 | 0 | Wire on first try |

Only paths 2 and 3 append a wire to the report. Its capacity equals
the planned width `m = n + count(0) + 2`. The other paths leave the
dense input with the caller. In both cases live cells equal the returned
capacity plus one.

Status 0 denies the outer grant before any load. Status 1 denies the
procedure grant. Status 2 means no credit to publish a report.
Statuses 3 and 4 record host refusal and acceptance respectively.
Either spends one credit and exposes the attempted report. A successful
publication can carry a refused reservation.

[Source execution](../../../Proofs/OwnedFrame.lean) and
[reservation history](../../../Proofs/OwnedFrameTrace.lean) apply to
every dense input and storage grant. The [receipt proof](../../../Proofs/FrameReceipt.lean)
relates the path and charges to those results. Given staged input on
admission, [the byte proof](../../../Proofs/FrameTargetBytes.lean)
covers ordinary and watched memory, guest costs and the host reply.
[Their composition](../../../Proofs/FrameLowering.lean) recovers the
exact owner and usage from the attempted transfer whenever the transport
is funded and has a credit, including the step refund on path 1.
The Wasm semantics and host assumptions are the [plugin assumptions](../../../docs/Verification.md).

## How small can the grant be?

For a given maximum length, ask for delivery of a wire on **every**
input up to that length. This is stronger than a paid return. With two
frames the [complete set of minimal grants](../../../Proofs/FrameDelivery.lean)
is as follows for `0 ≤ n ≤ 2047`.

| Worst case | Steps | Total cells |
| --- | ---: | ---: |
| First reservation succeeds | `34 + 23*n` | `3*n + 5` |
| Retry needed | `45 + 33*n` | `3*n + 4` |

An all-zero payload attains both bounds. At 2,048 words the same witness
needs a 4,098-word wire, so no grant guarantees delivery. Individual
payloads with fewer zeros can still succeed. These are source grants.
Publication separately requires a funded transport, credit and willing host.

```sh
g=examples/Grants.lean
lake env lean --run "$g" frame 3
lake env lean --run "$g" frame 3 --steps 103
lake env lean --run "$g" frame 3 --cells 13
lake env lean --run "$g" frame 2048
lake env lean --run "$g" frequencies 8064 128 --cells 8320
```

At length three, 103 steps require at least 14 cells. With only 13
cells the least grant is 144 steps. Mixing the cheaper coordinates loses
the guarantee. The same [minimum queries](../../../Lorenz/Offers.lean)
also work for [frequency clients](../../../Proofs/FrequencyOffers.lean).
That question asks whether **either implementation is admitted** at
two exact lengths, before value checks and publication. With 8,320
cells the scan fits at 9,291,273 steps. With 16,384 cells the indexed
implementation fits at 105,619. Pass `--frames N` to test another depth.
