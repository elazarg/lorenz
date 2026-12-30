# Lorenz

[![Check](https://github.com/elazarg/lorenz/actions/workflows/check.yml/badge.svg)](https://github.com/elazarg/lorenz/actions/workflows/check.yml)
[![Lean 4](https://img.shields.io/badge/Lean-4-blue)](lean-toolchain)
[![Dependencies: none](https://img.shields.io/badge/Lean_dependencies-none-brightgreen)](lake-manifest.json)

**Lorenz is a research language for programs that can be refused
resources.** A successful allocation can start work the caller cannot
afford. For [closed programs](#when-more-memory-costs-more-steps)
Lorenz can find every memory interval that pays for a required result.

For **Lorenz plugins compiled to WebAssembly**, the host can reserve
memory, guest instructions and call credits from the input lengths.
Given too few steps, cells or frames, the guest returns before loading
data or calling the host. A shortage of call credits can surface later.

Try the memory example below, then replace a frame decoder on a
single Wasm page. A lower worst-case price can cost more on one input.
See the [roadmap](docs/Roadmap.md) for what the experiments settled and
why we have paused feature development.

## Try it

Download the checker with its libraries, examples and guides. The
archive is a few megabytes. The checker runs without Lean. Install Node.js
to execute the WebAssembly examples.

```sh
curl -fL https://github.com/elazarg/lorenz/releases/download/nightly/lorenz-linux-x86_64.tar.gz | tar xz
cd lorenz-linux-x86_64
lorenz=./lorenz
"$lorenz" explore examples/ingest.lor 7
"$lorenz" check examples/plugins/receive.lor
```

Replace `linux-x86_64` with `linux-arm64` on ARM Linux or `macos-arm64` on Apple
silicon. On Windows use WSL. `"$lorenz" --help` lists every command.

<details>
<summary>Build from source</summary>

Install [elan](https://github.com/leanprover/elan), which fetches the right Lean
version. There are no other Lean dependencies.

```sh
git clone https://github.com/elazarg/lorenz && cd lorenz
lake build lorenz       # the checker alone; `lake build` adds the library proofs
lorenz=.lake/build/bin/lorenz
"$lorenz" explore examples/ingest.lor 7
"$lorenz" check examples/plugins/receive.lor
```

</details>

## When more memory costs more steps

The `explore` command shows the exact budget and result of a closed
program at every memory size from seven cells up.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/assets/budget-dark.svg">
  <img alt="Minimum steps for one program by memory size. With 7 or 8 cells it needs 49 steps, with 9 or 10 it needs 56, and from 11 up it needs 46. A 50-step budget fails only at 9 and 10." src="docs/assets/budget-light.svg">
</picture>

This [40-line program](examples/ingest.lor) runs on a 50-step budget with 7 cells
of memory and with 11. **With 9 cells it is rejected.** The extra memory lets a
retry succeed, and finishing that work costs more steps. Testing the smallest
and largest sizes would miss it. Lorenz finds every such interval.

```console
minimum for cells>=7 draw=56 frames=2
cells=7..8 draw=49 work=49 peak=7 frames=2 drops=[[99],[42],[11,23]]
cells=9..10 draw=56 work=56 peak=9 frames=2 drops=[[99],[],[11,23,31]]
cells=11..inf draw=46 work=46 peak=11 frames=2 drops=[[99],[],[11,23,31]]
```

`draw` is the exact minimum budget. `drops` is the data the program hands back.
With 56 steps, every pool of 9 cells or more delivers sample `31`.
[The proof for this source file](docs/Funding.md) separates funding a
refusal from guaranteeing delivery.
[Related work on gas](docs/Research.md#success-in-separate-budget-ranges-is-already-described-for-ethereum-gas)
also shows that successful budgets can form separate intervals.

We saw a similar effect in [C++ stable partition](experiments/review/partition/README.md).
On one batch of 4,096 records the library used 6,144 moves with no
scratch, 12,289 with half a buffer and 10,241 with a full buffer.
The input matters. Two other batches of the same length rule out
every fixed capacity for a 10,500-move promise. Python supplied the
branch prices from the readiness bits. Lorenz checked the resulting
resource model.

## Decode a frame on a budget

The [receiver](examples/plugins/receive.lor) accepts up to 4,096 words.
A doubled zero represents a zero in the payload. A single zero followed
by one ends the frame. Compile once, then supply the data at run time.

```sh
out=$(mktemp -d)
src=examples/plugins/receive.lor
"$lorenz" compile "$src" "$out/read.wasm" --pages 1
"$lorenz" certify "$src" "$out/read.wasm" --pages 1
node tools/plugin.mjs "$out/read.wasm" 42,0,0,7,0,1 59 12 1 1
node tools/plugin.mjs "$out/read.wasm" 42,0,0,7,0,1 58 12 1 1
```

The last four numbers grant steps, cells, frames and call credits.
Six input words require `8 × 6 + 11 = 59` steps. With one step less,
the guest stops before its first input load and keeps the credit.

```text
{"status":4,"sent":[42,0,7],"spent":1,"remaining":0}
{"status":0,"sent":null,"spent":0,"remaining":1}
```

## Replace the decoder without changing the client

The [first decoder](examples/plugins/decode-frame.lorlib) tests for
ordinary data first. The [second](examples/plugins/decode-frame-fast.lorlib)
tests for an escape first. Run these commands in the same shell.

```sh
old=examples/plugins/decode-frame.lorlib
new=examples/plugins/decode-frame-fast.lorlib
"$lorenz" relink "$src" "$old" "$new" --same
"$lorenz" compile "$src" "$out/other.wasm" --pages 1 --replace "$old" "$new" --same
"$lorenz" trace "$src" --wasm "$out/read.wasm" 42,0,0,7,0,1 59 12 1 1
"$lorenz" trace "$src" --wasm "$out/other.wasm" 42,0,0,7,0,1 59 12 1 1 --replace "$old" "$new" --same
```

Both offer `[42,0,7]` and spend one credit. The second has a lower
operation ceiling over the full input range, 127,023 versus 135,215.
On these six words it does **more** work, 215 guest operations versus 203.

[`--same`](docs/PluginReplacement.md) checks admission and offers for
every input and grant, including malformed frames and host refusals.
Without it, a cheaper plugin can pass the price check and give a wrong
answer. [`--fit`](docs/Fit.md) can prove the original budget against
a new body even when its published price is higher. You can combine both.

In a [trial of eight payment suppliers](experiments/review/suppliers/RESULTS.md),
three first drafts met the client's budget. All eight final submissions
did. Only two finals proved matching behavior. Both compiled to the
reference bytes.

The download checks Lorenz programs. A separate [source-tree
experiment](experiments/compiler/ceilings/README.md) proved instruction
ceilings on ten known Wasm binaries compiled from C. In a [frozen test
on ten outside library functions](experiments/review/outside/RESULTS.md)
all ten ran. The reader refused eight, so only two could have passed.
The search found a proof for neither. We stopped pursuing a general
Wasm deployment tool.

<details>
<summary>A larger example with host lookups and a retained audit</summary>

## Budget a batch before reading the data

A [payment worker](experiments/review/batch/README.md) decodes a binary
message, groups payees, checks a policy snapshot and appends a report
to an audit buffer. It uses three compiled modules. In this example
the caller knows only the message length and current audit size.

```sh
LORENZ="$lorenz" node experiments/review/batch/funded.mjs
```

Twelve bytes and a three-word audit need at most 4,414 transport steps,
60 cells, one frame and nine host calls. The separate owner grant covers
growth. This message uses five calls and appends `[501,3200,300,733,1200,0]`.
[One more cell](experiments/review/batch/README.md#predict-the-next-call)
can let the owner start a write it cannot finish. A second
[compiled function](examples/compiler/batch-window.lorlib) chooses
the largest grant that guarantees a reply for every report size
within the bound. Try two messages of equal length with one or two
distinct payees.

```sh
LORENZ="$lorenz" node experiments/review/batch/window.mjs
```

With 47 steps offered it grants 19 of 20 cells. One payee fits.
Two get a storage refusal with nine steps returned. At 66 steps
[both writes fit](experiments/review/batch/README.md#choose-a-grant-that-guarantees-a-reply).

[Compare the planner’s three providers](experiments/review/batch/README.md#replace-the-policy-under-a-target-limit)
with the same client. An early exit lowers the reserve to 3,262 steps.
[Named records](docs/PluginRows.md) bring it to 2,434 steps and 48 cells
but need deeper control flow. The [planner](Proofs/BatchChoices.lean)
finds the lowest certified operation ceiling that fits both the host
and the request. A [compiled Lorenz function](examples/compiler/batch-quote.lorlib) calculates
the grant from the two lengths. [A separate proof](Proofs/BatchPolicy.lean) checks
the same queries, reports and refusals whenever the policy gates agree.
A [fourth provider](experiments/review/batch/README.md#when-two-payees-dominate)
can be faster when two payees dominate. It has a higher worst-case price.

```sh
LORENZ="$lorenz" node experiments/review/batch/providers.mjs
```

[Install another supplier](experiments/review/batch/README.md#install-a-supplier-outside-the-fixed-list)
against the record policy. The checker must prove matching offers and
the old budget, then certify the submitted Wasm under the host's limits.
The new supplier needs no entry in the planner's list or separate Lean
proof. Try the calibration example and four incorrect replacements.

```sh
LORENZ="$lorenz" node experiments/review/batch/supplier.mjs
```

This calibration changes the tests and bookkeeping within one algorithm.
The [independent trial](experiments/review/suppliers/RESULTS.md) found
that the other three grouping strategies all needed a proof the checker
could not produce.

</details>

<details>
<summary>Library prices, quotas and compiling a closed program</summary>

## What you can ask

**What does this library cost?** A price is part of a function's interface, and
the checker rejects a body unless it can prove the bound.

```v
fn encode(mut array buf, word previous) steps at_most 9*n + 1 {
  for sample in buf {
    set sample = sample - previous;
    set previous = previous + sample;
  }
}
```

**What if a closed program promises a particular result?** This replacement passes the interface and
price check, and gives the right answer in small pools. It writes a wrong word
only once there is *more* memory. Lorenz rechecks the client's promise at every size
and names the first one that breaks:

```console
$ lorenz relink examples/log/compact.lor examples/log/buffered.lorlib examples/log/wrong-word.lorlib
relinked client: at 9 cells, expected drops=[[41,52],[]], observed drops=[[41,208],[]]
```

**Can I hand out part of my allowance?** Quotas are values that cannot be copied
or silently dropped. This client owns five calls and lends two to a library it
has not seen. Lorenz proves that exactly one is spent, whichever conforming library
is linked:

```v
pool steps 11 cells 3 frames 1 spends (Calls = 1)
  with (quota(Calls) budget = 5) {
  if split budget 2 as allowance {
    call process(allowance);
    merge allowance into budget;
  } else {}
}
```

**Can I run it without the checker?** Compile to a standalone module under a target budget,
then check the bytes independently of the compiler that made them. The program
in the chart becomes 202 bytes and executes at most 18 WebAssembly instructions.

```sh
out=$(mktemp -d)
"$lorenz" compile examples/ingest.lor "$out/ingest.wasm" --ops 18 --stack 2
"$lorenz" certify examples/ingest.lor "$out/ingest.wasm" --ops 18 --stack 2
node tools/run.mjs "$out/ingest.wasm" 56 9 2
```

</details>

## What the proofs cover

| Lean proves | Outside the proofs |
| --- | --- |
| Accepted budgets suffice at every covered memory size | Elapsed time. A step is an abstract unit with a [published price](docs/Prices.md) |
| Promised data and quota spending hold for the linked program | That a promise says what its author meant |
| Portable budgets hold for every conforming library | The file loader and command-line formatting |
| The [plugin checker](docs/PluginCompiler.md#what-the-checker-proves) recognizes the submitted bytes against a plan. A second decoder checks admission. [Direct word guests](Lorenz/Plugin/DirectDispatch.lean) with the default publication port have a proof for the complete function, including [both frame decoders](Proofs/ReceiveInstructions.lean). The model proves the outcome, memory accesses and operation ceiling. | Agreement with standard Wasm and the engine, the remaining modeled instruction sequences and the host. [Independent engines](experiments/compiler/talos/README.md) test this boundary. |

Every push rebuilds the proofs, runs the examples against independent Python
models and [audits the axioms](tests/Audit.lean). Only Lean's standard
`propext`, `Classical.choice` and `Quot.sound` are allowed.
[Verification](docs/Verification.md) names the theorem behind each command.

## Where to go next

| You want to | Read |
| --- | --- |
| See every feature with commands to run | [Tour](docs/Tour.md) |
| Process runtime input | [Plugins](docs/Plugins.md), [owning procedures](docs/Owners.md) and [two-array append](docs/OwnerAppend.md) |
| Write a program | [Pools and procedures](docs/Pool.md), then the [library catalogue](lib/README.md) |
| Understand the theory | [Model](docs/Model.md) |
| Check the trust story | [Verification](docs/Verification.md) |
| Prove your own laws about Lorenz code | [Libraries in Lean](docs/Lean.md) |
| Compare with related work | [Lorenz and Rattle](docs/Rattle.md), [survey of agent and resource languages](experiments/quotas/SURVEY.md) |
| Browse everything | [Documentation index](docs/README.md) |

## Why it exists

Lorenz is a research project about code written by AI and reviewed by people. The
question is whether an author who sees only a library's public contract can
[predict a budget](docs/Goal.md), and whether a reviewer can check that promise
without reading the implementation.

The evidence is early. In [one exercise](trials/03-sampler/runs/opus-5.6/RESULTS.md),
ten fresh sessions of an AI model saw only a library's interface and the guides.
All ten predicted 109 steps, 30 cells and 1 frame exactly, by hand, on their
only attempt. A [wider study](trials/04-difficulty/RESULTS.md) of 86 small tasks
found no hard skill for two stronger models and a few for a small one. In
[another](trials/05-plugins/RESULTS.md), the same models built 42 small plugins
and replaced their libraries without seeing the originals. No person has tried either yet.

Version 0.1 is a research prototype. We maintain the compiler and proofs.
The name honors Edward Lorenz, who showed how a small change in starting
conditions can flip an outcome.

## License

[Apache-2.0](LICENSE)
