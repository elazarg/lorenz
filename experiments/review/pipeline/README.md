# Should framed payouts use two passes?

Run `python3 -B experiments/review/pipeline/check.py` with Node and the built
checker. It certifies five Wasm binaries, reuses each instance across requests
and checks 1,174 cases per configuration against a Python frame decoder and
the [payout oracle](../../../tests/plugin_readers.py). The policy is a separate
reader. The expected total is a word. The effect creates a JSON report with
exclusive file creation. A preexisting file forces refusal and must survive.

[The host](chain.mjs) chains [receive](../../../examples/plugins/receive.lor)
and [payout](../../../examples/plugins/payout-lengths.lor) in all four provider
combinations. It checks both lengths and a combined grant before staging,
accepts the first callback, copies the decoded batch into the second module,
passes on the remaining credit and handles the final callback. Only the two
individual programs have certificates. The combined gate and routing are
trusted JavaScript. The host sees the entire batch even when policy rejects it.

| Request with two credits | Chain callbacks | [Hand fusion](fused.lor) callbacks |
| --- | --- | --- |
| Short grant or malformed frame | 0 | 0 |
| Valid frame, payout rejected | 1 | 0 |
| Report accepted or refused | 2 | 1 |

Each callback costs one credit. With one credit a valid report gets through
only under fusion. With zero credits a valid frame stops the chain before
policy validation. The harness checks input reads, payloads, spent credits
and file contents, including one-step, one-cell and one-frame shortfalls.

## Reservation before reading

Let `n` and `p` be wire and policy lengths, each at most 512. The pinned
[plugin prices](../../../docs/Plugins.md) include four steps per invocation.
Decode needs `8n + 11` steps and at most `n` output words. Substitute that
width for the unknown batch length in payout's `21n² + 10np + 37n + 31`.

| Implementation | Steps | Peak guest cells | Wasm pages |
| --- | --- | --- | --- |
| Sequential plugins | 21n² + 10np + 45n + 42 | max(2n, 2n+p) | 1 + 1 |
| Hand fusion | 19n² + 8np + 65n + 31 | 2n+p | 1 |

Both need one active frame. The peak counts one executing guest at a time.
Both module memories remain allocated, and the host copy costs up to `n`
additional words. A single module keeping both readers, a batch and a report
in disjoint regions would reserve `3n+p` cells. These controls cannot certify
that design or establish confidentiality against the host.

## Why the comparison matters

For twenty payments to ID zero, the chain needs 84,796 steps up front.
Quoting after decoding would need only 36,418, but could deny the request
after the first paid callback. Fusion reserves 78,089. It exploits positive
amounts to simplify the frame grammar and scans the encoded data repeatedly.
Changing either provider independently now requires revisiting that logic.

| Input | Original chain | Both replacements | Fusion |
| --- | ---: | ---: | ---: |
| Twenty payments to zero | 28,783 | 5,214 | 6,762 |
| Twenty distinct payees | 34,685 | 33,823 | 39,965 |
| Same with trailing zero | 1,191 | 1,353 | 40,538 |
| Same with trailing nine | 1,191 | 1,353 | 1,621 |

These are guest instructions from `trace`, excluding host costs. A trailing
nine trips a cap during a rescan. A trailing zero survives until the final
framing check. Fusion wins on memory and callbacks here. The case for
composition rests on preserving provider swaps and early rejection while
eliminating the intermediate callback.
