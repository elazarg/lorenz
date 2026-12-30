# Reserve for the actual input length

A payment batch of six words, encoding three payments, used 405 guest
instructions. If a host has 1,000 instructions left and wants to keep
300 for the next job, which price can justify starting this call?

| Payment 7 | Reserved | Fits the available 700? |
| --- | ---: | --- |
| Single maximum for 512 words | 1,075,057 | No |
| First class, up to 32 words | 5,857 | No |
| Length 6 | 566 | Yes |

If the host charges the whole reservation it has 434 left. With a
matching meter it can release 161, leaving 595. That accounting applies
even if the guest stops early. The next job's behavior and any work in
callbacks are separate questions.

## Evidence

The [three proofs](../../../Proofs/CeilingPrices.lean) use the **same
literal bytes** as the [constant proofs](../../../Proofs/CeilingExamples.lean).
The schedules were written by hand after studying proposals for
different limits. Lean proves each formula for every admitted first
argument and every execution prefix. No success, well-formed data or
fixed host replies are assumed. Arithmetic below is on natural numbers.

| Guest | Input words n | Proved price |
| --- | ---: | --- |
| Frame 1 | 0–4,096 | 76 + 31 × max(0, n − 2) |
| Warehouse 1 | 0–9,600 | 2,147 + 1,854 × floor(n / 3) |
| Payment 7 | 0–512 | 113 + 103m + 16m² for m = floor(n / 2) |

The formula uses the original length even if the guest changes its
argument. For the payment loop, each remaining record can need a
search through earlier records. Charging a full row each time is
sufficient and can overestimate the cost. The
[general proof rule](../../../Lorenz/Wasm/Ceiling/Check.lean)
requires every path to pay for the next control point. The length is a
proof parameter and costs no guest storage.

[`Priced.weaken` and `Priced.min`](../../../Lorenz/Wasm/Ceiling/Certificate.lean)
allow a caller to round up or use the lower of two checked prices
on the same domain. Rounding the input length upward only works if
the new charge covers the old one. The rule makes no monotonicity
assumption. [Settlement](../../../Lorenz/Wasm/Ceiling/Settlement.lean)
reuses the language's demand algebra. Given a quote `q`, measured
prefix cost `k` and continuation need `r`, the exact initial requirement
for that trace is `max(q, k + r)`. Before seeing the trace, `q + r`
suffices.

## What a simpler pricing policy saves

Round each length up to the first covering class in 32, 64, 128,
and successive doublings, ending at the deployment limit. Use the
formula at each class limit. Check every rounding inequality.
For comparison add the reservations over all the original requests
that received enough source steps, cells and frames, including
malformed data, business refusals and interrupted calls.

| Guest | Requests | Deployment total | Class total | Length total | Saved vs classes |
| --- | ---: | ---: | ---: | ---: | ---: |
| Frame 1 | 9,521 | 1,209,071,790 | 357,845,518 | 266,202,295 | 25.6% |
| Warehouse 1 | 11,749 | 69,729,692,303 | 36,448,000,643 | 28,826,210,351 | 20.9% |
| Payment 7 | 969 | 1,041,730,233 | 67,443,081 | 51,007,419 | 24.4% |

These are test mixes with many boundary cases. Giving each length
one vote instead changes the savings to 25.0%, 20.9% and 41.2%
respectively. A smaller first class would help the short requests.
The replay does not measure throughput, concurrency or the value to an
outside operator. A deployment-only decision can use a single proof.

## Repeat from the repository root

Use the [original toolchain](../../review/suppliers/PIN.md), WABT and
Lean. [The Lean program](Quotes.lean) matches the files to the literal
bytes and emits the schedules directly from the theorems.
[The Node driver](quotes.mjs) repeats the original tests on bare and
metered executions under these quotes, including grant denials.
Oversize requests fall outside the theorem and the totals.

```sh
tool=experiments/compiler/ceilings
work=$(mktemp -d)
lake build Proofs.CeilingPrices
node "$tool/subjects.mjs" "$work/modules"
node "$tool/quotes.mjs" "$work/modules"
```

With [Z3 available](README.md#try-one-module), try the alternative of
asking the original fixed-limit checker for a separate proof at each
class limit. This takes several minutes.

```sh
python3 -B "$tool/buckets.py" "$work/modules" > "$work/buckets.jsonl"
node "$tool/quotes.mjs" "$work/modules" "$work/buckets.jsonl"
```

All 23 independently searched fixed-limit proofs succeeded and matched
the formulas at the class limits. One run took 310 seconds including
search and kernel checking. The three hand-written schedules took 55
seconds to build together with their imports already built. This timing
excludes finding the formulas and writing their loop balances. The
automatic search currently supplies fixed-limit proofs only.
