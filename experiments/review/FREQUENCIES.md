# Which frequency query fits?

A host has `n` event keys and `q` requested keys. For each requested
key, in order, return the number of events equal to it. Repeated keys
produce repeated answers. Event keys outside `[0,n)` never contribute.
One request outside this range invalidates the batch. An empty request
is valid even on empty input.

The [histogram](../../examples/plugins/frequencies.lor) builds `n`
private counters and [looks up](../../examples/plugins/gather-valid.lorlib)
the requested values. The [rescan](../../examples/plugins/frequencies-scan.lor)
restarts at the first event for each request. It needs only the answer
buffer. Both compile to one WebAssembly page at `n ≤ 8064` and `q ≤ 128`.
Each needs one source frame and can spend one publication credit.

| Resource | Histogram | Rescan |
| --- | ---: | ---: |
| Source steps | 13n + 6q + 19 | 9nq + 12q + 9 |
| Source cells | 2n + 2q | n + 2q |
| Guest operation ceiling | 60n + 33q + 120 | (22n + 39)q + 71 |
| Guest frames | 2 | 1 |
| Module bytes | 580 | 355 |

## A single rectangle loses information

Use 8,064 events and 128 requests. For each grant the table lists every
algorithm the caller can fund. Each row grants one frame.

| Steps | Cells | Admitted |
| ---: | ---: | --- |
| 105,619 | 16,384 | Histogram |
| 9,291,273 | 8,320 | Rescan |
| 105,619 | 8,320 | Neither |
| 9,291,273 | 16,384 | Both |

Taking the cheaper number in each column promises the third row.
Taking both larger numbers excludes the first two. A caller can instead
check both complete prices before staging input, then run one algorithm.
This works because a caller can choose before any observable effect.
Invalid input, a missing credit or a refusal after publication ends the
attempt. Switching algorithms then would change the public contract.

## A source step and a guest operation answer different questions

At `n = 64` and `q = 2` the histogram asks for fewer steps (863 vs 1,185)
and more guest operations (4,026 vs 2,965). With a 3,000-operation guest
limit and enough source funding, only the rescan fits. At `q = 3` the
histogram wins on both ceilings. Actual work still depends on the input.

| Events | Three queries for key zero | Histogram | Rescan |
| --- | --- | ---: | ---: |
| 64 zeroes | Each returns 64 | 4,059 | 4,406 |
| 0 through 63 | Each returns 1 | 4,059 | 3,650 |

The last two columns count executed guest operations in the current
build. The rescan increments only on a match. Minimizing the certified
ceiling has a different objective from minimizing visits on a particular
payload. Neither measurement predicts elapsed time.

## What the proof covers

[`Frequencies.same`](../../Proofs/FrequenciesBytes.lean) checks both
submitted binaries. For every representable pair of inputs and every
grant, the same publication decision and payload follow exactly when
the funding decisions agree. A failed query can leave different private
words. [The usage laws](../../Proofs/FrequenciesUsage.lean) account for
those writes and the charge for each validation path. The
[host selector](../../docs/PluginHost.md#choose-an-algorithm-under-both-grants)
can use either funded implementation.

## Replay

Run `python3 -B tests/plugin_frequencies.py` after `lake build lorenz`.
Use `--lorenz PATH` for another compiler. With WABT the test counts
visits, reads and writes against the decoded programs. With Node it
runs the full-page cases, checks grants before staging and reuses one
instance per request shape across different inputs and host replies.
The prices exclude host work, including certification and selection.
