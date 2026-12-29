# Lorenz and Anthropic’s Rattle

*[Rattle research preview](https://github.com/anthropics/rattle)
reviewed 21 December 2026 · Lorenz results updated 29 December 2026*

Suppose a library promises to decode a valid message if the caller provides
enough space. **Enough space for what?** The result must fit the output
buffer. The implementation also needs room to run, including temporary
storage and the call stack. A proof of the first condition can leave the
second open.

Rattle carries functional contracts through an optimizing compiler to a
model of executable bytes. Lorenz lets a caller check two budgets. One
covers the source program. A second covers a particular implementation
in a restricted WebAssembly model. A library’s published source price
alone cannot tell a caller how much machine stack space to reserve.
Anthropic identifies resource exhaustion as an
[open research problem](https://github.com/anthropics/rattle/blob/main/README.md).

## What each system checks

| Question | Rattle | Lorenz |
| --- | --- | --- |
| How does the author state a law? | Rust-like functions carry `requires` and `ensures` written in AnTT. Borrow checking, tactics and handwritten proofs discharge obligations. | Lorenz checks a limited vocabulary of public facts and prices. Authors can attach stronger laws to the same exports in Lean. |
| What does termination mean? | A `#[total]` function must terminate under the scheduling assumptions and cannot panic. Resource exhaustion remains possible. | The reference interpreter computes a result and a receipt. Admission checks that each modeled gate can be funded. A charged refusal can be that result. |
| What can a caller budget? | Programs can specify buffer requirements. The backend theorem bounds certain requests in aggregate, permits stack overflow at calls and gives no time bound. | A public bill bounds source steps, cells and frames. A WebAssembly certificate bounds instructions, operand and control depths, locals, pages and module bytes. |
| Where does the proof end? | The frontend’s translation to MIR is trusted. For covered builds without foreign code, backend refinement relates a modeled x86-64 Linux process to MIR under stated assumptions. | Lean connects a typed pool or word helper to a model of the decoded WebAssembly bytes. A separate model covers selected integer maps on AMD GPUs. Native engine stack space, physical memory and elapsed time remain outside these guarantees. |

See Rattle’s [language guide](https://github.com/anthropics/rattle/blob/main/rattle/docs/GUIDE.md),
[backend theorem](https://github.com/anthropics/rattle/blob/main/rattle/compiler/backend/refinement/README.md)
and [trust assumptions](https://github.com/anthropics/rattle/blob/main/rattle/docs/THREAT_MODEL.md).
The Lorenz [verification guide](Verification.md) identifies the theorem and
premises behind each command.

## Two ways to ask whether a program will deliver

### Rattle’s decoder

Three [zlib implementations](https://github.com/anthropics/rattle/blob/main/rattle/examples/zlib/README.md)
share a specification, including one using handwritten AVX-512 assembly.
For a valid stream, a `TooSmall` result implies that the decoded bytes
would exceed the supplied output buffer. A decoder that always returns
`TooSmall` would violate the contract. Malformed streams have a different
rule.

This is a meaningful progress guarantee about the algorithm. An executable
that exhausts its stack immediately can still satisfy the backend theorem.
The caller needs a separate reason to believe the process will reach the
point where it can return a result.

### The Lorenz ingest client

The [client](../examples/ingest.lor) tries to append sample 31. If storage
is refused, it keeps packet 42 pending, drops a decoding buffer and retries.
Run these commands from the repository root after `lake build`.

```sh
lorenz=.lake/build/bin/lorenz
"$lorenz" explore examples/ingest.lor 7
"$lorenz" require examples/ingest.lor 56 2 --drops 99 - 11,23,31
```

| Cells | Minimum step draw at two frames | Outcome |
| --- | ---: | --- |
| 7–8 | 49 | Both attempts refuse. Packet 42 remains pending. |
| 9–10 | 56 | The retry delivers sample 31 and retires packet 42. |
| 11 and above | 46 | The first attempt delivers the sample. |

A 50-step draw admits the first and last intervals but misses the middle
one. Testing just the smallest and largest pools would miss that failure.
With 56 steps and two frames, `require` establishes that **nine cells is the
minimum storage threshold that guarantees delivery from there on**.

The claim covers this linked program. A [portable price](Portable.md)
can guarantee admission across replacements while the result changes.
A caller relying on particular words needs a delivery check after relinking
or evidence that the replacement satisfies a sufficiently strong law.

## How proofs compose

Rattle’s zlib example shows how far implementations can diverge while
meeting one behavioral specification. The Lorenz [paired reader](Resumption.md#pair-two-readers)
shows why the choice of specification matters. Replacing an unmatched
word with zero preserves every published length. It breaks the promise
that both remaining sequences are returned intact.

The [Duet proof](../Proofs/Duet.lean) uses the selected readers’ sequence
laws. A [third library](../Proofs/Primed.lean) uses Duet’s start and step
laws to prove that it gets back the exact two words it pushed. Lorenz checks
the yield and remaining lengths. Lean checks the word-level argument.
The [proof guide](Lean.md#compose-procedure-laws) explains when a linked
body proof can supply a law for the next caller.

There is also a human question. Can an unfamiliar author predict the
budget before running the checker? In the [label press pilot](../trials/02-handoff/REPORT.md),
the author’s hand calculation matched the portable estimate of 108 steps,
33 cells and two frames. That is one successful prediction. It establishes
neither a general usability result nor a comparison with Rattle users.

## What survives compilation

Try the middle interval. The [pool compiler](Compiler.md) specializes
the closed ingest client on changes in the available storage. Source
steps, cells and frames remain inputs supplied at runtime.

```sh
out=$(mktemp -d)
"$lorenz" compile examples/ingest.lor "$out/ingest.wasm" --ops 18 --stack 2
"$lorenz" certify examples/ingest.lor "$out/ingest.wasm" --ops 18 --stack 2
node tools/run.mjs "$out/ingest.wasm" 56 9 2
```

The first reservation falls two cells short. The client drops the
decoder and retries successfully. A compiler that released the decoder
early and skipped the refusal could deliver the same arrays. It would
fail [validation](Verification.md#compiled-webassembly) because the
receipt must also preserve the reservation decisions and their order.
At 50 steps and nine cells, the module must return a denial. The host
prints `denied`. The source interpreter can say which budget ran out.

The [compiler study](../experiments/compiler/REPORT.md) found several
implementations with the same source behavior. All four use three
parameters and one fixed page of linear memory.

| Compile options | Instruction ceiling | Operand depth | Control depth | Module bytes |
| --- | ---: | ---: | ---: | ---: |
| `--baseline` | 22 | 2 | 5 | 239 |
| Default | 18 | 3 | 2 | 197 |
| `--ops 18 --stack 2` | 18 | 2 | 3 | 202 |
| `--control 0` | 33 | 4 | 0 | 188 |

The 56 source steps buy the same delivery in every row. The target
budget buys execution of a particular module, including dispatch and
return. [One proof](CompilerProof.md) fixes both the source texts and
the binary of a smaller client and derives its exact quota refund.

The scope matters. Ingest has fixed data and no external services. Its
compiled module selects among precomputed receipts. An open word helper
can [compute on fresh arguments](Compiler.md#open-words-and-compiler-feedback)
but has no dynamic storage. A general rule deriving sufficient native
stack and allocation budgets from a replaceable library’s public price
remains open.
