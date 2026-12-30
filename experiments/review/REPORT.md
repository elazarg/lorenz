# Which guarantees survive composition?

Results of the [review plan](PLAN.md) through `8ef15f5`. The main design
change was to separate **the result a client promises** from the account
of **everything released while producing it**. The main change in deployment
was to admit inputs the compiler has never seen. A small binary for a
fixed example tells us little about the cost of the next request.

## One request after compilation

Compile a decoder once, provide new words, replace the decoder, and repeat
with the same client and admission policy. The [walkthrough](../../docs/Plugins.md)
includes the commands. Steps, cells, quota, guest instructions and host
CPU time are distinct measurements.

| Implementation | Wasm bytes | Guest operations on six words | Operation ceiling through 4,096 words | Control peak |
| --- | ---: | ---: | ---: | ---: |
| Original | 321 | 226 | 151,599 | 6 |
| Replacement | 321 | 234 | 143,407 | 5 |

These are reference builds. The [selection study](OPTIMIZE.md)
repeats the comparison after scalar optimization and extends it to an
independent policy input.

The replacement improves the ceiling while doing more work on this input.
At six words it could also pass the source gate at 53 steps. The client
fixes the threshold at 59 so a previous denial cannot become a host call.
The general replacement test alone promises neither identical payloads
nor identical denial. [The proof for these binaries](../../Proofs/Receive.lean)
covers both, for every input, allowance, credit and host reply. Only
initialized input and actually produced output are accessible in the
checked execution. A failed parse may still have written scratch.

[Node and the independent meter](../../tests/plugins.py) agreed on 1,857
requests per provider. [Talos and WABT](../compiler/talos/README.md)
replayed 32 calls, including a refusal, an empty publication and a length
above the limit. The external checks test the correspondence of the model
to actual WebAssembly. The host can perform a file write. The proof only
prices the guest and counts the attempt.

A second [client](../../examples/plugins/csv-column.lor) selects a CSV
column. It exercises raw input bytes, two scalar arguments, a helper,
and a result that can grow by one word. Python and Node agreed on 4,054
requests. One module handles files through 8,191 bytes on a single page.
A separate nested-scan test runs 100 by 100 visits without unrolling them.

A host-side regression showed up only with the larger inputs. Reading
an unchanged parameter traversed the trace of every earlier assignment.
At 8,191 bytes, [the replay](locals.py) used 7.71 CPU seconds before and
0.13 after keeping one value per slot, with the same 639,002 guest
operations. These are observations from one run. [The formal bound](../../Lorenz/Plugin/Locals.lean)
is on the number of retained bindings.

## Client evidence

The same 28 named pools and imports from `68d08a0` went through both
checkers. Each row asks a different question.

| Question | Baseline | Reviewed |
| --- | ---: | ---: |
| Selected code meets its declared header | 28/28 | 28/28 |
| Static linked estimate fits the repeated numeric limits | 12/28 | 13/28 |
| Portable admission at the header limits | 12/28 | 12/28 |
| Portable admission and every header observation | 6/28 | 6/28 |
| Spending at the portable estimate | 11/13 | 11/13 |
| Exact release list at that estimate | 1/21 | 1/21 |
| Same arrays as a final sequence of whole releases | 5/21 | 7/21 |

`portable --header` agrees with restating the obligations on all 28.
Changing one expected empty array to `[17]` leaves the admission result
unchanged. Both linked and strict portable checks reject that claim.
A matching suffix is also weak evidence for authorship. A provider that
privately released `[17]` made a suffix test pass even when the client's
first actual result was `[99]`.

For 64 distinct results the [publication experiment](publication.py)
measured a peak of two linked cells and a portable estimate of five.
Holding all results to the end took 128 and 257. Immediate ordinary
releases used as little memory as publication but established only
the last result across replacements. Keep the audit trace, and let the
client mark results with `publish` as soon as they are ready.
The original 21 exact release requests above were left unchanged.

## Which abstractions paid for themselves?

* **Conservation.** The [account proof](../../Lorenz/Accounts.lean) already
  rules out making credit. Feeding this fact back into the [call transfer](../../Lorenz/QuotaFacts.lean)
  tightened a three-call example from `0..7` to `1..7` at 59 steps,
  13 cells and one frame. The [controls](../../tests/quotas.py) realize
  both endpoints. Per-output bounds can still lose a joint bound after
  splitting and rejoining balances.
* **What the caller buys.** A payment, a returned owner and the next
  affordable operation have to describe the same exit.
  [Worker receipts](../../docs/Purchase.md) keep this correlation.
  The [allocation experiment](ECONOMY.md) found cases where no single
  system of unit prices selects the best feasible schedule. Keep the
  scheduling objective outside the core.
* **Growth.** Report the order of the published formula. Claim tight
  execution costs only with additional evidence such as the
  [search proof](../../Proofs/SearchPrice.lean). Fixing a reader can
  change the answer. The [one-row edit distance](distance.py) matched
  320 independent calculations, including the final row. Keep the exact
  finite allowance for admission.
* **Optimization.** Reusing a slot did nothing on 16 ordinary word
  examples in the first experiment. At 128 repeated squarings it cut
  128 locals to one. With live inputs it cut 130 to three. The [probe](reuse.py)
  also checks changed code. Later removal of inert work improved two
  ordinary examples. For `score` the change was 122 to 80 operations,
  394 to 173 bytes and 19 to nine locals.
* **Native resources.** A proposed schedule can reduce registers without
  improving residency after rounding. In the [native study](NATIVE.md),
  ten to six registers did cross a threshold. The synthetic profile fit
  four groups instead of two. No device timing follows. The
  [timing model](../../Lorenz/Timing.lean) allows an explicit distance
  and service time when available. Array length alone cannot supply them.

## Reproduce the comparison

Use a saved checker from each revision for historical comparisons. For
the scope test freeze the imports as well as the clients because a newer
provider can use syntax the baseline did not understand.

```sh
lake build
lake env lean tests/Audit.lean
lake test
python3 -B tests/wasm.py --all
review=experiments/review
fixed=$(mktemp -d)
git archive 68d08a0 examples lib | tar -x -C "$fixed"
python3 -B "$review/scope.py" --corpus "$fixed" --details
python3 -B "$review/publication.py"
python3 -B "$review/locals.py"
python3 -B "$review/reuse.py"
python3 -B "$review/distance.py"
python3 -B "$review/economy.py"
```

Pass `--baseline-only --lorenz PATH` to `scope.py` and `publication.py`
for `68d08a0`. Use `--previous PATH` with `locals.py` for `1470000`
and `reuse.py` for `9a71252`. The native and external replay studies have
their own setup instructions. The [author trials](../../trials/04-difficulty/RESULTS.md)
are separate evidence. Passing a compiler test says nothing about a
person's ability to write the program.
