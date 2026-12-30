# From Lorenz source to checked WebAssembly

For data supplied after compilation, start with [plugins](Plugins.md).
A plugin loops over the host's input arrays and can spend a call credit to
publish the result. The pool examples below are closed programs. Their
runtime arguments are allowances, and they return a receipt.

Run these commands in the unpacked download or from the repository
root after `lake build lorenz`. The Lorenz executable builds and checks
the binary. Node runs it without Lorenz or Lean.

```sh
lorenz=./lorenz
[ -x "$lorenz" ] || lorenz=.lake/build/bin/lorenz
out=$(mktemp -d)
"$lorenz" target examples/ingest.lor
"$lorenz" compile examples/ingest.lor "$out/ingest.wasm" --ops 18 --stack 2
"$lorenz" certify examples/ingest.lor "$out/ingest.wasm" --ops 18 --stack 2
node tools/run.mjs "$out/ingest.wasm" 56 9 2
"$lorenz" trace examples/ingest.lor 56 9 2
```

The last two commands produce the same trace. At nine cells the first
reservation falls two cells short. The program drops the decoder and
retries. At eleven cells the first attempt succeeds. Both paths deliver
the same arrays. They use different resources and leave different records.

```sh
node tools/run.mjs "$out/ingest.wasm" 50 7 2
node tools/run.mjs "$out/ingest.wasm" 50 9 2
node tools/run.mjs "$out/ingest.wasm" 50 11 2
```

The middle invocation prints `denied` and exits with status 1. The first
one succeeds with two charged refusals. The last one succeeds without a
refusal. A program that always delivers those final arrays would fail
validation.

## Deploy from a declared minimum

By default every triple of unsigned 32-bit inputs must agree with the
source. This includes storage **below** the minimum promised by the
author. For a deployment that can deny smaller requests, use the same
`--from-header` policy when compiling and certifying.

```sh
"$lorenz" compile examples/ingest.lor "$out/deployed.wasm" --from-header --pages 1
"$lorenz" certify examples/ingest.lor "$out/deployed.wasm" --from-header --pages 1
node tools/run.mjs "$out/deployed.wasm" 56 9 2
```

For this client the floor is nine cells. A call at seven cells now
returns zero, even with ample steps and frames. At nine and above the
original step and frame gates, reservation decisions, charges, published
results and private events all survive. This also covers calls with fewer
steps or frames than the declared allowance. With default ranking the
module shrinks from 197 bytes to 154. Both certify at 18 operations.

The named header must hold and every coordinate must fit the ABI. That
gives a concrete, successful call at the declared triple, even if the
minimum cell count is the largest representable word. In unrestricted
mode, a faithful implementation can deny all inputs. The checker reports
`all-denial` when this happens.

A [replacement test](../tests/deployment.py) changes a provider only
on a path below the promised storage. The two unrestricted modules take
one and three pages. Both restricted modules fit the same one-page cap
at 1,007 bytes and twelve operations. Always validate the replacement
with the required policy and target caps. Another compatible provider
changes the recorded reservation, so reusing the old bytes fails.

## Choose a target budget

The pool arguments are unsigned 32-bit **Lorenz** steps, cells and frames.
`--allow` limits the initial named grants at compile and certification
time. Target limits apply to a different machine. For example, the Lorenz bill
can stay at 56 steps while the target instruction ceiling falls from 22
to 18. Both bills include the work required to reach their result.

| Option | What the validator checks |
| --- | --- |
| `--ops N` | Executed WebAssembly instructions per invocation, including dispatch, local stores and an explicit return. `else` and `end` delimit blocks. |
| `--stack N` | Maximum simultaneously live i32 operands. |
| `--control N` | Maximum nested `if` labels on a path. One function activation is assumed. |
| `--locals N` | Parameters plus declared i32 locals. |
| `--pages N` | Fixed 65,536-byte linear memory pages. |
| `--bytes N` | Length of the complete binary module. |

Combine caps freely. `target` shows alternatives that trade one resource
for another. `--min bytes` ranks fitting plans by module size. Any cost in
the table works, with `ops` as the default. `--baseline` selects a reference
lowering. A search miss reports the checked alternatives. It gives no
impossibility proof. `compile` creates a new file after validation and
refuses to overwrite an existing file.

```sh
"$lorenz" target examples/ingest.lor --baseline
"$lorenz" target examples/ingest.lor --control 0
"$lorenz" target examples/quotas/retry.lor --allow Calls=5,Slots=1
"$lorenz" compile examples/stock/receipts.lor "$out/stock.wasm" --min bytes
"$lorenz" certify examples/stock/receipts.lor "$out/stock.wasm" --allow Boards=3,Chips=5,Calls=4
node tools/run.mjs "$out/stock.wasm" 85 8 1
```

## Budget the host reader

The WebAssembly function returns an address. For a pool, `receipt_bytes`
is a separate upper bound on the bytes the host reads to recover **one**
result. Cap it on `target`, `compile` or `certify` with `--receipt-bytes N`.
The six machine costs remain available for `--min`. A word function
returns its value directly and takes no receipt cap.

```sh
"$lorenz" target examples/ingest.lor --receipt-bytes 30
"$lorenz" compile examples/ingest.lor "$out/small.wasm" --from-header --receipt-bytes 29
"$lorenz" certify examples/ingest.lor "$out/small.wasm" --from-header --receipt-bytes 29
```

Ingest needs at most 30 bytes across all inputs. Denying pools below
nine cells removes the longest record and reduces this bound to 29.
Returning zero reads zero bytes. On admission the [reader](../Lorenz/Wasm/Receipt.lean)
counts the four-byte header plus the span from the returned offset to
the end of that receipt. The span includes all charges, lengths, tags,
quota names, reservation outcomes, private drops and publications.
Padding **inside** an encoded integer counts. Gaps before the record,
other records and trailing bytes are outside the read.

For example, consider this pool with one iteration or 1,500.

```v
pool { repeat 1500 { array a; push a 42; drop a; } }
```

| Iterations | Operations | Pages | Module bytes | Receipt bytes |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 10 | 1 | 95 | 15 |
| 1,500 | 10 | 1 | 6,099 | 6,015 |

The [regression test](../tests/receipt_budget.py) also submits modules
with padded fields and counts reads in an independent Python decoder.
The cap applies to the complete audit receipt even if the caller only
uses the published results. With Node and WABT installed, run
`python3 -B tests/receipt_budget.py --all` to replay the examples under
both applicable storage policies.

## Submitting a competing implementation

Pass `--candidate FILE.wasm` to `target` or `compile` to add an external
proposal to the search. You can submit up to eight. Every submitted file
must validate against the source and any `--result` clause. A rejected
submission fails the command even if the built-in optimizer finds a
valid alternative. Machine and receipt caps apply to the winner. The order of
submission breaks exact ties. Use `certify` to examine just one file.

## What is compiled

[Open plugins](Plugins.md) compile their loops, memory accesses and
metered host calls. For a [supported owning procedure](Owners.md),
`--owner PROC --upto N` generates a plugin from the original typed
procedure. The certificate tells the host whether to keep the initialized
prefix or to stage it for a scan or allocating stream. Both return a
tagged receipt. The [owning frame example](Owners.md#retry-a-frame-reservation)
compiles directly from its procedure library. Lean connects the
compiled bytes to the source owner, including a retry and step refund.
[Replacing an import](Owners.md#replace-an-imported-stream) also checks
the transport price and wire format. Add `--same` for identical admission
and offers.

A closed linked pool has no input arrays or external services. The only
open values are its three allowances. Lorenz specializes the program on
intervals of free cells, using the proof that all reservation decisions
stay fixed until the next possible change. On a funded path it stores
each refusal's absolute threshold. Subtract the actual opening cells
to recover the shortfall. On a denied path saturating subtraction could
destroy that relation, so the partition first isolates the denied part
at the required peak. The compiler retains the step and frame gates.

The resulting module implements `run(i32, i32, i32) -> i32`. It returns
zero for denial or an offset into the exported `memory`. Each complete
receipt contains all three peaks and signed net debits, each array
release with its capacity and words, reservation decisions and all quota
movements. Release tag 1 denotes `drop` and tag 4 denotes `publish`.
The payloads have identical layouts. Substituting one tag for the other
fails certification. The JavaScript reader includes a `published` list
of buffers when one or more publications occurred.
The host [reader](../tools/run.mjs) restores distances and renders the
trace. It does no Lorenz evaluation. All records are visible to the host.
Do not put secrets in a compiled pool.

The [search](../Lorenz/Wasm/Dispatch.lean) tries storage comparisons, eager
selection, conditional dispatch, common gates and sharing of identical
receipts. A comparison produces zero or one, so multiplying an address
by the flag can replace a conditional. Small tables try every consecutive
split under a local dominance rule. Above sixteen entries search uses
balanced splits and limits the alternatives retained at each node.

## Open words and compiler feedback

A named `fn` can run on arbitrary arguments supplied **after** compilation.
The ABI is `run(i32, ...) -> i32` with no memory or imports. For example,

```sh
"$lorenz" compile examples/words.lor "$out/digits.wasm" --word pairScore --result 30
node tools/run.mjs "$out/digits.wasm" 7 123
"$lorenz" target examples/words.lor --word pairScore --baseline
"$lorenz" target examples/words.lor --word pairScore --min bytes
"$lorenz" target examples/compiler/fields.lorlib --word shiftWindow --control 0
"$lorenz" price examples/compiler/fields.lorlib lane 0
```

The call returns 13. `pairScore` includes two calls to a helper with an
early loop exit. The [symbolic interpreter](../Lorenz/ScalarCode.lean) recovers
the word returned on each path. The [emitter](../Lorenz/Wasm/WordEmit.lean)
tries sharing local values, reordering operands, simplifying expressions
and choosing between branches and eager selection. It handles division by
zero and large shifts explicitly. For `shiftWindow` the count is masked
to 31 so the guard can be omitted. The linked view may unfold callees.

The generator also asks whether going past a zero test would leave the
answer unchanged. With `score`, after `x` reaches zero every future digit
is zero and every division leaves zero. The word solver proves the two
results equal for all inputs. A loop that also adds one per visit fails
this check. The original source price still includes every guard.

A lowering can introduce additional reads. For example, `min(total, 15)`
compares `total` and can then return it. The generator tries saving
that computation and recycling the slot when both reads are finished.
Together these choices give `score` a validated candidate with 80
instructions, 9 locals and 3 stack entries. With `--stack 2` the solver
can use a different schedule with 120 instructions and 3 locals. The
[replay](../experiments/review/reuse.py) compares this choice with the
earlier default on a fixed list of helpers.

The [validator](../Lorenz/Wasm/WordCheck.lean) follows assignments in the
decoded module and proves that the computation is total, including unused
instructions. [Rewrites](../Lorenz/Wasm/Rewrite.lean) establish equality with
the source for **every** input.

When substitution would expand a small program into an oversized formula,
the compiler retries with [one symbolic name per assignment](../Lorenz/Wasm/Bindings.lean).
A [backward liveness pass](../Lorenz/Wasm/Reuse.lean) proposes physical
locals to recycle after their final read. It counts both branches and
keeps dead assignments so that a trap cannot disappear. For example,
128 updates of `y = y * y` use 127 intermediate values and a final
multiplication. Each update can overwrite the input parameter. This
takes **one** physical local, 512 instructions and 932 bytes. The
`--baseline` version needs 128 locals and 934 bytes.

The [checker](../Lorenz/Wasm/Shared.lean) reads the bytes independently.
A read refers to the latest symbolic value assigned to that physical
position. An assignment can replace any initialized local, including
a parameter, or initialize the next fresh slot. It must consume the
whole operand stack outside of any conditional. A module can contain
at most 4,096 assignments and 4,096 physical locals including parameters.
The checker can compare each symbolic assignment with the source. It can
also collect coefficients modulo 2³² after each assignment to compare
different schedules. With `y` initialized to `x`, twelve updates of
`y = y + y` give `x * 4096`. After 32 updates the result is always zero.

Each symbolic loop permits 128 visits and each linked expression permits
4,096 nodes. The initial expansion has 262,144 work units. The shared
retry has 65,536 across extraction, linked calls and slot assignment,
with a maximum nesting depth of 1,024. Each attempt to recover a single
formula from a binding sequence has 65,536 work units. Decoded expressions
have a separate budget of 1,048,576 units per reconstruction attempt.
Unsupported bodies, exhausted budgets and unproved equalities yield an
inconclusive result. Ordinary helper execution still works outside this
fragment.

`--result N` asks for an unsigned upper bound. The proof may use the
published source bound, the range derived from the decoded code, or both.
`Kernel.paid` connects the target result to a funded Lorenz call. The Lorenz step
price stays fixed when the target code gets cheaper.

This works in the other direction during `lorenz check`. In
[fields.lorlib](../examples/compiler/fields.lorlib), `lane` promises at most
15. Its two locals hold `header & 12` and `header & 7`. Even adding the two
mask bounds gives 19 because bit two appears twice. The optimizer proposes
`header & 15`. After validating its bytes against the original function,
the checker uses the new range to prove the source promise. `lorenz price`
reports the original ceiling and the size of the witness. Changing the
claim to 14 fails. A caller can now prove `lane(header) + 1 <= 16`.

This fallback runs before publishing the proposed bound. It uses the
contract view, where calls have only their published formulas, so no
hidden body becomes part of another library's argument. A different
target can reuse the resulting mathematical fact about the Lorenz helper.
When an unpublished word result is unused, [dependency checking](Scalar.md)
can establish a public formula without inspecting that body. The
[feedback tests](../tests/feedback.py) change the hidden implementation
and check the same bytes again. The original Lorenz source price remains
in force, including calls the machine can omit.

For an external implementation, add `--suggest` to a word command.
The [LLVM example](LLVM.md#recovering-a-source-promise) shows how to
recover an exact source formula, prove it again without LLVM and use it
in another compilation. The same option works on
[certified GPU maps](Gpu.md#what-the-checks-establish).

## Budget several calls to one word function

Suppose a host reads eight fields of the [worker's request quote](../experiments/review/batch/README.md#how-the-host-gets-a-quote).
Each call passes the next field number in `axis`. Tell the checker
`--sweep axis 8`. The other arguments can change on every call.
The [analyzer](../Lorenz/Wasm/Sweep.lean) specializes the decoded
instructions to indices 0 through 7 and adds their operation ceilings.

```sh
src=examples/compiler/batch-quote.lorlib
"$lorenz" target "$src" --word quote --sweep axis 8
"$lorenz" compile "$src" "$out/quote.wasm" --word quote --sweep axis 8 \
  --min request-ops --request-ops 576
"$lorenz" certify "$src" "$out/quote.wasm" --word quote --sweep axis 8 --request-ops 576
node tools/run.mjs "$out/quote.wasm" 0 12 3 0
```

The last command asks for field zero of the Rows quote for 12 bytes
and three audit words. It returns 2,434 transport steps.

| Objective and caps | Operations per call | All eight calls | Module bytes | Stack |
| --- | ---: | ---: | ---: | ---: |
| Default | 126 | 830 | 635 | 4 |
| `--min request-ops` | 130 | 576 | 1,498 | 5 |
| `--min request-ops --stack 4` | 134 | 608 | 1,525 | 4 |

The shortest total uses more instructions on its longest path. A cap
of 575 rules out all candidates in this search. `--ops` still bounds
a single call on **any** arguments. Result promises also hold outside
the sweep. `--request-ops` applies to the specified sequence. Repeating
a costly field eight times is a different request.

Use a named parameter and a count from 1 through 256. The caller
issues the calls. No host loop or automatic result collection is
inserted into the binary.

## Evidence and assumptions

1. [Specialization](../Lorenz/Wasm/Pool.lean) proves coverage and exact behavior
   from the elaborated program. Named source headers and grant caps are
   checked before code generation.
2. The [binary reader](../Lorenz/Wasm/Decode.lean) accepts a restricted
   [WebAssembly Core 1](https://www.w3.org/TR/wasm-core-1/) grammar. It
   reconstructs a single typed function with no calls, imports, writes to
   memory or loops. It checks section boundaries, reads initialized locals
   and requires one result per branch.
3. [Abstract interpretation](../Lorenz/Wasm/Analyze.lean) of that function
   bounds values and path costs on each input region. The
   [validator](../Lorenz/Wasm/Validate.lean) checks admission and reads each
   expected receipt from the actual data segment. `certify` can check a
   different generator's module without rerunning the optimizer.
4. `Certificate.run` in [Certificate.lean](../Lorenz/Wasm/Certificate.lean)
   proves successful metered execution for any target allowance covering
   the validated bill. `Pool.refines` covers **all** representable
   budgets. `Pool.delivers_iff` transports a Lorenz goal in either direction,
   including spending and ordered data. A relink needs fresh validation.

A [source-to-binary proof](CompilerProof.md) fixes two Lorenz files and the
153 bytes of a module. It derives the exact spending and refund for
every admissible storage size.

The theorem ends at Lorenz's executable model of the decoded subset. It assumes
that the host supplies the indicated arguments, sufficient resources
and the certified bytes, and leaves the data segment intact. The mapping
from this model to the external WebAssembly specification, the runtime,
JIT and hardware is tested empirically. The receipt bound covers input
bytes in the modeled reader. Host allocations, formatting, processing time,
native stack bytes, compilation and module instantiation remain unbounded
by this proof. The file loader, CLI and Lean executable have the assumptions
listed in [Verification](Verification.md). Only run trusted modules or
bytes you have certified against your intended source.
