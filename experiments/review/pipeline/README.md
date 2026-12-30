# Should framed payouts use two passes?

[One plugin with two passes](../../../examples/plugins/framed-payout.lor)
keeps both providers replaceable and makes only the final callback.
[Hand fusion](fused.lor) needs fewer cells. It exploits positive amounts to
simplify framing, interleaves the two algorithms and repeatedly scans the wire.

Run `python3 -B experiments/review/pipeline/check.py` with Node and the built
checker. It certifies nine Wasm binaries and checks 1,174 cases per configuration
against a Python decoder and the [payout oracle](../../../tests/plugin_readers.py).
The policy is a separate reader. The expected total is a word. Every two-pass
variant also runs the 1,138 ordinary and boundary cases with one credit.
The effect creates a JSON report exclusively. An existing file forces refusal
and must survive.

## Who sees the batch?

[The host control](chain.mjs) chains [receive](../../../examples/plugins/receive.lor)
and [payout](../../../examples/plugins/payout-lengths.lor). Trusted JavaScript
checks both lengths and the combined grant before staging. It accepts the
first callback, copies the batch into the second module and passes on the
remaining credit. The host receives the batch even when policy rejects it.

| Request with two credits | Host chain callbacks | Hand fusion | Two-pass plugin |
| --- | ---: | ---: | ---: |
| Short grant or malformed frame | 0 | 0 | 0 |
| Valid frame, payout rejected | 1 | 0 | 0 |
| Report accepted or refused | 2 | 1 | 1 |

Each callback costs one credit. With zero credits a valid frame stops the host
chain before policy validation. The single-module designs can still validate.
They stage both inputs after admission. The two-pass plugin passes the actual
batch length to payout in guest memory and skips payout on a bad frame.
Keeping the batch out of callbacks gives no secrecy against the host.

The harness checks staging reads, payloads, spent credits, file contents and
one-unit shortfalls in steps, cells and frames. Both modular designs exercise
all four provider combinations. The double swap passes `--replace` twice to the
same client and checks that reversing the two independent substitutions
produces identical bytes.

## Reservation before reading

Let `n` and `p` be wire and policy lengths, each at most 512. Decode promises
`8n + 7` pass steps and at most `n` words. Substitute this width for the batch
length in payout's `21n² + 10np + 37n + 27`. Two separate invocations add
eight steps. The [combined gate](../../../Lorenz/Plugin/Pipeline/Price.lean)
adds six, charging for dispatch and a test per pass, one split and one call.

| Implementation | Steps | Peak guest cells | Wasm pages |
| --- | --- | --- | --- |
| Sequential plugins | 21n² + 10np + 45n + 42 | max(2n, 2n+p) | 1 + 1 |
| Hand fusion | 19n² + 8np + 65n + 31 | 2n+p | 1 |
| Two-pass plugin | 21n² + 10np + 45n + 40 | 3n+p | 1 |

All three require one source frame. The two-pass target reports two guest
frames. Its disjoint batch and report regions each reserve `n` cells.
Sequential peak counts one executing guest at a time. Both module memories
remain allocated, and the host copy costs up to `n` additional words.

## Measured costs

These are guest instructions from `trace`, excluding host costs. Swapped columns
use both replacements. A trailing nine trips a cap during a fused rescan.
A trailing zero survives until the last framing check.

| Input | Host | Host swapped | Fusion | Two-pass | Two-pass swapped |
| --- | ---: | ---: | ---: | ---: | ---: |
| Twenty payments to zero | 28,783 | 5,214 | 6,762 | 28,785 | 5,216 |
| Twenty distinct payees | 34,685 | 33,823 | 39,965 | 34,687 | 33,825 |
| Same with trailing zero | 1,191 | 1,353 | 40,538 | 1,231 | 1,393 |
| Same with trailing nine | 1,191 | 1,353 | 1,621 | 1,231 | 1,393 |

The original two-pass plugin leaves substantial source grants unused.

| Input | Reserved steps | Unused steps | Reserved cells | Unused cells |
| --- | ---: | ---: | ---: | ---: |
| Twenty payments to zero | 84,794 | 68,898 | 188 | 82 |
| Twenty distinct payees | 55,774 | 38,822 | 166 | 4 |
| Either trailing word | 58,004 | 57,778 | 169 | 46 |

For twenty payments to zero, doubling each zero and adding the terminator
takes 40 words to 62. Pricing payout at 62 accounts for 48,378 extra steps.
The host chain reserves 84,796 up front. Quoting after decoding would need
only 36,418, but could deny the request after the first paid callback.
Fusion reserves 78,089.

The [reservation experiment](RESERVATIONS.md) tests whether a smaller
grant would actually deliver more reports. An exact count helps when
steps alone are scarce. With both steps and cells constrained, even
a perfect count recovered only 5 of 96 valid payout requests.
