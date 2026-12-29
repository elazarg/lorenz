# Review of the V core language, second pass

- **Date:** 2026-12-16.
- **Reviewed:** commit `704ef7f` and the uncommitted `greenfield/` directory as it stood that evening.
- **Previous review:** `v-core-language-review.md`, written against commit `32f4e36`. "Defect 1" to "Defect 9" below are its numbers. New defects are labelled G (for `greenfield/`) and O (for the original checker) so the two lists do not collide.
- **Changes made by this review:** none, apart from adding this file.

## Verdict

"The core language" now means two implementations. `V/` is the original checker. `greenfield/` is a rewrite, called V2 here, that elaborates every construct into one typed calculus.

1. **Both checkers held.** Two proof audits and three black-box campaigns found no accepted program that broke a printed bound, an exact-result claim or a delivery promise, and no theorem that fails. Both trees build with no `sorry` and depend only on Lean's three standard axioms.
2. **The nine defects from the first review are fixed**, two of them partly (Defects 2 and 8).
3. **The first review's main criticism was answered by a rewrite, not a repair.** It said that `V/Core.lean` models pure functions only, so owners, streams and pools each carry their own semantics. That file is byte-identical today. V2 is the core that review asked for: one calculus under every layer, in about a quarter of the code.
4. **V2 cannot replace the original yet.** It lacks three things the original has: refusing expensive work before doing it, owner contracts a caller can reason from, and error messages with line numbers. Its proofs also stop at the typed term; the code that turns text into terms has almost no theorems.
5. **The most serious new defect is in V2: the checker's own running time is bounded by nothing it checks.** A pool that declares a budget of 10 steps keeps `v2 check` busy for more than a minute. The original refuses the equivalent program in 0.01 s. Three more inputs, each under 2,200 bytes, take 12 s, 77 s and more than 40 s.
6. **The project has to say which of the two is the language.** The first review's top recommendation was "pick one language". There are now more languages than before, and nothing in the repository says which one new work should target.

## Scope and method

- **What was reviewed.** Both implementations: their design, their proofs, their command-line behaviour and their documents. Other sessions were editing `greenfield/`, so all probing ran against a frozen copy. The copy still matched the working tree when this file was written.
- **How.** I read the V2 core modules and documents in full and the changed parts of the original. Five independent reviewers then attacked one area each: V2 proofs, V2 pools, V2 helpers and array functions, the original's new proofs, and regressions in the original. Three of them wrote random program generators with independent Python models of the semantics.
- **What counts as confirmed.** Every item in the defect tables was re-run by me from its reproducer. The fuzz campaign totals are the reviewers' own runs and were not repeated; they are marked as such.

## What it does and why

- **Purpose.** V makes cost part of a function's interface. A function publishes a bound on abstract steps, live memory cells and call frames. A caller pays a grant before the call and gets the unused part back. A function that cannot be shown to fit its bound does not compile.
- **Refusal is a value.** A request for storage can be turned down. The request is still charged, the original array comes back unchanged, and the caller decides what to do next. Which requests succeed depends on how much memory is free, so the same program can take different paths in different pools.
- **Audience.** AI authors write the programs and proofs. A human reviews a printed contract and checks small arithmetic instead of reading the implementation.
- **What V2 adds.** A closed program (a *pool*) can open with a header of the form `pool steps S cells C frames F delivers (...)`. The checker then proves that the program finishes within that budget and drops exactly the listed arrays in every pool with at least `C` cells, not only in the one that was run.

That last point matters more than it looks, because admission is not monotone in memory. `v2 explore examples/prepare.v2 0` shows a shipped program that works with 7 cells, fails with 8 to 10 and works again from 11. A larger pool lets an optional reservation succeed, and that commits the program to a path that needs more. Testing at one size says nothing about the next.

## How it works

### The original checker (`V/`)

The first review describes it and the description still holds. In brief:

- **Proof-carrying compilation.** Each checker elaborates syntax into a Lean function bundled with a proof of its bound.
- **Cost algebra.** Bounds are polynomials in `n` and `bits(n)` with a verified normal form, compared coefficient by coefficient.
- **Five layers**, each with its own grammar and checker: word functions, array functions, streams, owning functions and pools.

Eighteen commits separate the two reviews (5,611 lines added under `V/` and `Main.lean`). They added:

- an amortised bound for owning functions, so repeated reservations no longer multiply coefficients;
- independent semantic rules for a fragment of owning functions (see "The bad");
- symmetric comparison handling in the exact-result prover;
- parser recovery with one diagnostic per bad declaration, and a `path:line` for the failing statement;
- hexadecimal literals and conditional blocks in streams.

### V2 (`greenfield/`)

Everything in V2 is one small calculus instantiated several times.

- **Demand algebra** (`V2/Resource.lean`, 331 lines). A demand is a pair: the peak balance needed on entry and the signed net change on exit. Sequencing is `peak = max(p1, n1 + p2)`, `net = n1 + n2`. A branch takes both maxima. Steps, cells and frames use the same rule.
- **Typed commands** (`V2/Core.lean`, 151 lines). `Prog Op α β` has fifteen constructors: skip, tick, one primitive, sequence, `first`, swap, unit, ununit, dist, assoc, two injections, branch, a fixed-count loop and call. No constructor duplicates or discards a value, so the structural rules are linear by construction. The primitive set `Op` is a parameter.
- **Reference run and admission** (`V2/Admission.lean`). `run` computes the result and the exact demand of the path that the free cells select. `attempt` pays gate by gate and stops at the first one it cannot fund. `Prog.admit_iff` proves the two agree.
- **Storage primitives** (`V2/Buffer.lean`, `V2/Store.lean`). A buffer is a list with a capacity and a proof that it fits. `reserve` doubles the block, needs the new block to fit while the old one is still live, and otherwise returns the original buffer with a charge.
- **Two static bounds** (`V2/Static.lean`, `V2/AmortizedCheck.lean`, `V2/Check.lean`). One propagates logical size. The other carries a potential `max(0, 2*len - cap)` per buffer, so repeated appends are priced linearly. Both are proved against `run`, and the checker prints the smaller.
- **Conservation** (`V2/Conservation.lean`). A closed program returns every cell and frame and cannot create credit.
- **Behaviour is piecewise constant in pool size** (`V2/Stable.lean`, `V2/Verify.lean`, `V2/Profile.lean`, `V2/Require.lean`). Each refused request records how many more cells it needed. Nothing changes until the pool grows by the smallest such shortfall. The checker jumps from one change point to the next and stops when a run has no refusal, which covers all larger pools. `verify`, `explore`, `require` and `compare` are all built on this.
- **Contracts for open programs** (`V2/Contract.lean`, 156 lines). A weakest-precondition transformer over `Prog` checks a client against the contracts of its imports. `Prog.link_sound` then covers every provider that meets them.
- **Frontends.** Each elaborates text into an intrinsically typed term:
  - structural notation (`V2/Source.lean`);
  - named pools and procedures, which own arrays (`V2/Pool.lean`, `V2/Scope.lean`);
  - word *helpers* (`V2/Scalar*.lean`);
  - fixed-length array functions, called *kernels* here and `loan` in the tool's output (`V2/Loan*.lean`);
  - streams (`V2/Stream*.lean`);
  - modules and replacement (`V2/Modules.lean`, `V2/Replace.lean`).

  Helpers, kernels and streams are their own `Prog` instances. They enter a pool as a single `edit` primitive that carries a proved price.

## The good

### V2

- **One calculus, and it is small.** 9,644 lines against 35,836. The demand algebra, the admission theorem and conservation are each stated once and used by every layer.
- **Guarantees for all pool sizes.** `verify` and `delivers` are proved for every pool at or above the stated size. The original still checks one concrete run.
- **Ownership errors are caught statically on every branch.** A pool that drops an array in one arm of an `if` and not the other is rejected (`different live owners [t, a] and [t]`). The original accepts the same mistake when the leaking arm does not execute (O7).
- **The commands agree with each other.** A reviewer's 1,994 random pools and 235,548 CLI calls found no disagreement between `check`, `run`, `funding`, `trace`, `explore`, `require`, `verify` and an independent Python model of the store. `funding` was minimal in every case: one step or one frame less failed.
- **Refusals behave as specified.** A refused `reserve` left length, capacity and contents unchanged and was charged, in every probe.
- **Streams are simpler.** `stream evens(mut array dst, array src) steps infer { for x in src { if x % 2 == 0 { emit dst x; } } }` checks directly at `9*n + 1`.
- **The documents are reproducible.** Every command in `README.md`, `Source.md`, `Pool.md`, `Scalar.md`, `Loan.md`, `Stream.md`, `Modules.md` and `Log.md` printed what the document says. Two overstatements are listed under G10 and G13.
- **Robust against malformed input.** 129,822 mutated example files produced exit codes 0 and 1 only: no crash, panic or stack overflow. In a reviewer's tests every documented size limit but one was accepted at N and rejected at N + 1; the 256-type-node limit was not tried.

### The original

- **Admission still precedes work.** A call priced at 1.5 billion steps is refused in 0.01 s (`need 1500000008 free steps, only 10 guaranteed`).
- **The amortised owner bound is real.** Defect 2's chain now prints `capacity + 24*n + 39` at depth 3 and checks depth 19 in 0.01 s. In a reviewer's 42,793 traced calls with 87,583 reservation attempts, the need never exceeded a printed grant, and 6,141 runs funded with exactly the printed grant were all admitted.
- **The exact-result prover produces proofs, not verdicts.** A claim is accepted only with a Lean proof term. Four campaigns found no accepted false claim.
- **Diagnostics improved.** Three bad functions give three errors, each with `path:line` of the failing statement.
- **The test rig is strong.** `lake test`, the axiom audit and the 97-trace replay all pass, and the documents list what is not proved.

## The bad

### V2

1. **The checker does the work before deciding whether to admit it.** `Admission.attempt` evaluates a primitive's whole transition and then compares the charge with the budget. A helper is one primitive, so its entire loop runs first. Four inputs show the consequence (G1 to G4). This inverts the original's best property, and it sits badly in a language whose premise is that expensive work is refused up front. It follows from a deliberate choice: V2 charges a helper its actual path, where the original reserves the declared worst case and refunds the rest. The choice gives tighter budgets, but nothing limits the evaluation.
2. **The proofs stop at the typed term.** `V2/Loan.lean` (411 lines), `V2/Modules.lean`, `V2/Project.lean`, `V2/Scalar.lean`, `V2/ScalarParse.lean`, `V2/Variant.lean`, `V2/Visit.lean` and the stream parser contain no theorems; `V2/Pool.lean` has one. Three consequences:
   - **Index safety is an undischarged hypothesis.** The kernel machine reads an out-of-range index as 0. The theorem that rules this out assumes `Affine.in_bounds`, which nothing proves for elaborated kernels. A hand-built Lean kernel that indexes position 10 of a two-word array runs and is charged normally. No source program could be made to do this (4,392 random kernels), so today the guarantee is a tested property of an unverified elaborator.
   - **The headline theorems are about hand-built models.** 66 of the 351 theorems concern Lean terms written by hand for the examples. `v2 guarantee ingest 7` prints `draw=48 … frames=3`; the shipped `examples/ingest.v2` gives `draw=49 … frames=2`. They are different programs with the same name.
   - **Prices of embedded edits are declarations.** `Prog.prim` accepts any operation, and `Scope.pureEdit` attaches price 0 to an arbitrary Lean function. The typing of the storage operations prevents a buffer from being duplicated or dropped this way, but a zero-cost edit that rewrites a buffer's contents type-checks.
3. **The owner contract is one ceiling.** A procedure publishes `steps<=s+(P) cells<=2*s+K frames<=F`. There are no per-exit facts, no statement of progress and no relation between inputs and outputs. Only one shipped example uses a declared `budget`. In the original's corpus, 60 library files use `prove` clauses and 20 state per-exit facts.
4. **Clients are checked against provider code, not provider contracts.** A call expands the callee's body into the caller. Three consequences:
   - **An accepted replacement can break a client.** `check NEW --against OLD` accepted a provider whose ceiling is lower, and `relink` then failed for a client that verified with the old one, because the new provider is dearer on the path the client takes (G9).
   - **Depth is bounded by expansion.** A chain of procedures that each call the previous one twice is rejected at depth 12 with `pool exceeds 16384 operations` (G14).
   - **`Prog.link_sound` has one use**, at `V2/Retry.lean:109`, on a hand-written Lean client. No command reaches it.
5. **The sweep gives up on small programs.** The search over pool sizes stops after 256 change points. An eight-line program with one optional reservation exhausts it, and so does the true minimal header of a program with nine optional reservations (G5).
6. **The static estimate can be far above the truth.** A program that uses 4,055 steps is quoted 1,005,021, and `check FILE 10000 4096 5` rejects a budget that `run` accepts with the same numbers (G8).
7. **Diagnostics regressed.** The named frontend reports no line number, stops at the first error, prints the file name twice and exposes Lean constructor names (G12).
8. **It is again several sub-languages with different rules.** Helpers allow `let` only at the top and require a `steps` clause. Kernels make it optional. Streams have no `break`, `repeat` or early return. `&&` and `||` are lexed and then rejected. An `if x == 0` costs 1 step, `if x` 2, `if !x` 3 and `if x < 1` 4. No document tabulates the prices of the storage commands.
9. **The command line ships demonstrations as commands.** `booking`, `log`, `ingest`, `codec` and `guarantee` are hard-coded. The frontend for a file is chosen by looking at the tokens after `fn NAME (`, so `fn total(array a) returns word` is sent to the wrong parser.

### The original

1. **`V/Core.lean` is still not the core.** It is unchanged, and three more reference semantics were added beside it.
2. **The new independent semantics covers a fragment that the tool never identifies.** Rules now exist for reserve, fill, cancel, a ready/refused match, a simple `if`, a scalar `let`, a fixed borrow and a call, all on one buffer, with adequacy theorems (`reserve_adequate`, `Source.library_adequate`, `Plan.reservation_binding`, `Scenario.check_adequate`). Membership is stated by predicates (`Supported`, `Fragment`, `Basic`) that no command evaluates, so a user cannot tell whether a given function is inside. A reviewer's syntactic estimate is that about 14 of the 151 owning functions in the examples qualify and no example pool does. `docs/CoreLanguage.md` lists this item as "Implemented", which overstates it.
3. **Pool checking is still one concrete execution** (O7). `v check --portable`, proposed in `docs/CoreLanguage.md`, is not implemented.
4. **Bounds still explode when the amortised estimate is dropped.** One `borrow` between two calls is enough (O1). A bound the tool prints cannot always be written back as a declaration (O2).
5. **The prover is still brittle on independent guards** (O3) and its two range analyses disagree (O6).
6. **Several costs are still quadratic** (O4), and diagnostics stop silently at eight (O5).
7. **No bitwise or shift operators.** `x & 255` is `unexpected character '&'`. V2 has them.

### The project

- **Two implementations and no stated direction.** The top-level `README.md` gains one paragraph about `greenfield/` in the working tree. Nothing says whether V2 is an experiment or the successor.
- **Every feature now has to be judged twice.** V2 regressed on operand order in the exact prover, which the original fixed between the two reviews (G11). The original lacks the all-sizes guarantee that V2 has.
- **Everything new since the first review is one day old.** The eighteen commits and `greenfield/` carry the same date. The pace is impressive. It also means the new design has had no time to be used.

## Confirmed defects

Reproducers are in the appendix. Times are wall-clock on a six-core machine.

### V2

| ID | Kind | Defect | Evidence |
|---|---|---|---|
| G1 | Hang | Work precedes admission | A pool with header `steps 10` that calls a 300-million-iteration helper: `check` exceeds 60 s. Time is linear in the loop count (1M 2.2 s, 4M 9.0 s, 16M 35.7 s). `run` and `funding` behave the same. The original refuses the equivalent in 0.01 s. |
| G2 | Hang | Free loop visits are still executed | `repeat 10000000 { break; }` costs 12 steps and its `steps 20` header verifies, after 12.0 s. |
| G3 | Hang | Header check re-runs the program once per change point | A 687-byte pool: `check` 76.8 s with the header, 0.01 s without. `run` is as slow, because every command verifies the header first. A 701-byte variant took 306 s in a reviewer's run. |
| G4 | Hang | `steps at_most` comparison is exponential in nesting | A ceiling built by squaring `(n+bits(n)+1)` five times checks in 0.06 s, six times in 1.8 s, seven times (2,116 bytes) not within 40 s at 587 MB. A reviewer saw 4.3 GB one level higher. |
| G5 | Wrong answer | Spurious "inconclusive" | 600 pushes and one optional `reserve`: `require` and `explore FILE 0` print `inconclusive after 256 reservation changes`, while `verify … 1537 0` succeeds. Nine optional reservations: the true minimal header (9 cells) is rejected with `inconclusive after checking 9..265 cells`. |
| G6 | Wrong answer | Parser swallows a stray token | `returns (word array out)` and `for sample in 1 buf {` are accepted with the same result as the correct text. `V2/Pool.lean:432` and `V2/Loan.lean:167` write `if cond && (← accept "…")`; Lean hoists the nested action, so the token is consumed even when `cond` is false. |
| G7 | Usability | A wrong header disables every command | With `steps 4` on a program that needs 5, `check`, `funding`, `explore` and `trace` all print only `at 3 cells, need 1 step, only 0 available`. The total needed is never shown; the user must delete the header to learn it. |
| G8 | Precision | Static estimate off by a factor of 250 | A two-word kernel call followed by 1,000 pushes to another array: `steps<=1005021` against an exact 4,055. Each half alone is tight (19 against 19) or close (6,002 against 4,036). |
| G9 | Wrong answer | `check --against` and `relink` disagree with reality | (a) A replacement accepted by `--against` makes `relink` fail with `at 10 cells, need 1 step, only 0 available`. (b) `relink` reports `verified` for a provider that, once actually substituted, fails with `duplicate function 'twice'`. |
| G10 | Document mismatch | Kernel replacement depends on branch order | A strictly cheaper kernel is refused (`price unproved (max(2, 3*n + 1) + 4 <= max(2, 3*n + 1) + 8)`) and accepted when the old provider's `if` arms are swapped. `Modules.md` says maxima are compared arm by arm; that holds for streams only. |
| G11 | Incompleteness | Exact prover and range analysis | Unproved: `result == (x == y)` for `return y == x`; `result == min(x, 15)` for `min(15, x)`; `result == a` for `a + 0`. Rejected: `result <= 255` for `x & 0xff`; `result <= 7` for `a % 8`. |
| G12 | Usability | Diagnostics | No line number and first error only in the named frontend; `typo2.v2: typo2.v2: …`; `'a' has type V2.Static.Kind.sum (V2.Static.Kind.pending) (V2.Static.Kind.buffer), expected V2.Static.Kind.buffer`; a missing argument prints the whole usage text. |
| G13 | Document mismatch | "70 pass at their original ceilings" (`greenfield/README.md:219`) | 64 of the 75 kernels declare `steps infer` and have no ceiling. Of the 11 that declare one, 6 pass and 5 fail. `Loan.md` words it accurately. |
| G14 | Limit | Procedure calls are expanded | A doubling chain of procedures that each reserve is rejected at depth 12: `in 'f12', pool exceeds 16384 operations`. The message says "pool" for a procedure. |

### The original

| ID | Kind | Defect | Evidence |
|---|---|---|---|
| O1 | Precision | Residue of Defect 2 | With `borrow scan();` between two calls, depth 5 prints `grant at_most 25769803765*capacity + 13743895328*n + 221` and depth 12 is rejected: `ownership bound exceeds the 4096-bit coefficient limit`. |
| O2 | Usability | A printed bound cannot be declared | `v check` prints `also grant at_most capacity + 6*n + 9`. Declaring `prove { grant <= capacity + 6*n + 9; }` gives `cannot prove 2*capacity + 3*n + 9 ≤ capacity + 6*n + 9 by coefficient comparison`. |
| O3 | Incompleteness | Independent guards | Two guards on one local: the natural claim `x + (y == 0) + (y == 1)` is unproved. Ten guards: `exact result proof exceeded symbolic work limit`, for a true claim and a false one alike. |
| O4 | Performance | Quadratic costs | 16,000 `let` locals in one word function: 9.1 s. 32,000 trivial word functions: 9.7 s. 6,400 owner locals: 8.7 s (Defect 8's case, 400 locals, is now 0.04 s). A 2,000-level word call tree prints a step price about 600 digits long; word prices have no cap, unlike owner coefficients. |
| O5 | Usability | Diagnostics stop at eight | Twelve bad functions produce eight errors and no note that four were omitted. |
| O6 | Incompleteness | Range analyses disagree | `ensures result == 1 { return n % 16 <= 15; }` is accepted; `ensures result <= 15 { return n % 16; }` is rejected with `inferred upper bound 4294967295`. Also unproved: `0 <= x` as 1, and `x + y == y + x` as 1. |
| O7 | Design | Unexecuted branches are unchecked | `if len(a) == 1 { drop a; } else { };` passes; with `== 2` the same pool fails with `pool exited with live handle 'a'`. First review, criticism 5. |
| O8 | Minor | `python3 tests/core_language.py` with no argument ends in `IndexError` | It needs the CLI path as its first argument. With it, the suite passes. |

## Status of the first review

### Its nine defects

| # | Defect | Now |
|---|---|---|
| 1 | A carriage-return-only comment swallowed the file | Fixed. |
| 2 | Doubly exponential coefficients along a call chain | Fixed for chains of calls. Still present when anything sits between the calls (O1). |
| 3 | Shared type graph inside a product was exponential | Fixed: depth 26 in 0.01 s. |
| 4 | Five million nested parentheses aborted the process | Fixed: `nesting exceeds 1024 levels`, 0.05 s. |
| 5 | Position-dependent `word` marker | Fixed. |
| 6 | Prover rejected by operand order | Fixed in the original. Reintroduced in V2 (G11). |
| 7 | `short` printed as `full` | Fixed. |
| 8 | Superlinear costs | Long literals fixed. Owner locals 180 times faster at the reported size, still quadratic (O4). |
| 9 | Misleading "unknown array function" | Fixed: the message now names the shape mismatch. |

The four minor items (`owners` labels after a bare `borrow`, `1_0`, `9cells`, Lean names in `v compare`) are fixed.

### Its design criticisms

| # | Criticism | Original now | V2 |
|---|---|---|---|
| 1 | It is five languages; `docs/Design.md` describes a side experiment | Document rewritten. Still five layers. | A further five frontends, over one core. |
| 2 | The array layer is a catalogue of shapes | `ArrayStmt` has 22 constructors (was 21). | Kernels and streams are ordinary loops. |
| 3 | The core IR is not the core | Unchanged. | Resolved. |
| 4 | Owners and pools have no independent semantics | Partly: a fragment, not identified by the tool. | `run` is the reference for everything, but text to term is unproved. |
| 5 | Pool checking is concrete execution | Unchanged (O7). | Resolved for pool size and for branches. |
| 6 | Ownership syntax is positional | Unchanged. | Owners are named. |
| 7 | Thin expression language | Hex literals added. No bitwise, shift or logical operators. | Bitwise and shifts present. No `&&` or `||`. |
| 8 | Brittle exact-result prover | Symmetry fixed; straight-line limit doubled; independent guards still fail (O3). | Weaker than the original (G11). |
| 9 | Coarse diagnostics | Fixed, apart from O5. | Regressed (G12). |
| 10 | No separate compilation | `call contract` exists and held under test to depth 5. Whole-program linking was not re-examined. | Calls are expanded (G14). |
| 11 | Steps are abstract | Unchanged. | Unchanged. |

Row 10 for the original rests on a reviewer's runs; I checked the rest.

## The two generations side by side

| | Original (`V/`) | V2 (`greenfield/`) |
|---|---|---|
| Lean lines | 35,836 in 225 modules | 9,644 in 57 modules |
| Theorems | 1,186 | 351, of which 66 are about hand-built example models |
| Axiom audit | 20,941 declarations, standard axioms only | 7,176 declarations, standard axioms only |
| `lake test` | passes, 1 min 31 s | passes, 12 s |
| Core calculus | `Core.Program`, pure functions only | `Prog Op`, used by every layer |
| Admission before work | yes: 1.5 billion steps refused in 0.01 s | no: the call runs first |
| Closed pool check | one concrete path at one size | every pool at or above a size, proved |
| Branch not taken | unchecked | checked |
| Data promises | exact word formulas; `v compare` on two pools | exact word formulas; `delivers` for all pool sizes; `relink` |
| Owner contracts | grant, net debit, growth, extra cells, progress, per-exit facts, amortised pair | one ceiling |
| Provider-independent client proof | open problem | `Prog.link_sound`, reachable only from Lean |
| Call chains | summarised by contract | expanded at each call; limit 16,384 operations |
| Text-to-term proofs | every checker returns its proof with the term | elaborators are unproved |
| Diagnostics | `path:line`, up to eight errors | named frontend: no line, first error only |
| Examples | 327 files | 41 files |
| Backends, pipes, terminals, trials | yes | none |

## Recommendations, in order

1. **Decide which implementation is the language and write it down.** My recommendation is to make the V2 core the foundation and stop adding features to the original. The V2 core is the smaller and better-founded of the two, and its all-sizes guarantee answers a criticism the original has not been able to answer. Treat items 2 to 4 as the conditions for the switch.
2. **Bound the checker's own work in V2** (G1 to G4).
   - Run a helper with fuel equal to the steps still available, and refuse when the fuel runs out. The alternative is the original's rule: reserve the proved worst case and refund the rest, at the cost of looser budgets.
   - Leave a loop at `break` instead of visiting the remaining iterations for free.
   - Cap a sweep's total work, and say so when the cap is hit.
   - Limit the number of terms in a normalised ceiling polynomial.
3. **Close the gap between text and theorem in V2.**
   - Discharge `Affine.in_bounds` for every kernel the elaborator emits, or check indexes at run time and charge for it.
   - State one theorem per command that mentions the parsed program, in the style of the original's `WordSource.guarantees`.
   - Make the example theorems speak about the elaboration of the shipped example files, or delete the hand-built models and the `guarantee` command with them.
4. **Make contracts the unit of linking in V2.** Check a client against the contracts of its imports with `link_sound`. Add per-exit facts to procedure contracts. "Accepted by `--against`" then implies "`relink` succeeds" by theorem, and G9 and G14 disappear together.
5. **Fix the V2 command layer.** Raise or restructure the 256-change limit so that a shortfall jumps to the next real threshold (G5). Print the full requirement when a header is wrong (G7). Give the named frontend line numbers and more than one error (G12). Fix the two parser lines (G6). Make the estimate per buffer, not per program (G8).
6. **In the original, either finish or relabel.** Have `v check` report whether each owning function is inside the independently specified fragment. Change "Implemented" in `docs/CoreLanguage.md` to say what is covered. Fix O1 to O6 only if the original stays in use.
7. **Publish one price table and one expression grammar** for all V2 frontends.

## What was run

Read-only throughout. No build, update or clean was run; the existing builds were current with their sources.

| Check | Result |
|---|---|
| Original: `lake test` | Pass, 1 min 31 s |
| Original: `lake env lean tests/Audit.lean` | Pass, 20,941 declarations in 227 modules |
| Original: `bash tests/replay.sh` | Pass, 2 min 39 s |
| Original: `python3 -B tests/core_language.py .lake/build/bin/v` | Pass |
| V2: `lake test` | Pass, 12 s |
| V2: `lake env lean tests/Audit.lean` | Pass, 7,176 declarations in 59 modules |
| V2: search for `sorry`, `native_decide`, `axiom`, `unsafe`, `partial def`, `implemented_by`, `extern` | None |
| Every reproducer in the appendix, and the first review's nine | Re-run by me |

Reviewers' campaigns, not repeated by me:

| Area | Scale | False acceptances |
|---|---|---|
| V2 pools | 1,994 random programs, 235,548 CLI calls against a Python model; 12,920 `compare` checks; 468 replacement pairs | 0 |
| V2 helpers | 4,233 helpers, 159,376 result values; 5,348 accepted exact claims re-evaluated; about 11,800 mutated claims | 0 |
| V2 kernels | 4,392 kernels, 19,771 pool cases; 10,030 false ceilings | 0, and no out-of-range access |
| V2 streams | 7,581 streams, 22,654 cases | 0 |
| V2 replacement | 9,591 pairs, of which 6,462 false | 0 |
| V2 mutation | 129,822 mutants of shipped examples | no crash or hang |
| V2 proofs | axioms of 53 headline theorems; search for a counterexample to each | none found |
| Original: exact results | 9,943 accepted claims re-evaluated; about 120,000 false claims | 0 |
| Original: owners | 5,108 libraries, 24,590 pools, 42,793 calls | 0 |
| Original: streams | 6,536 functions, 21,413 runs | 0 |

Some of the original-checker counts come from console output that the reviewer did not save.

Not checked: the original's backends, pipes, terminals and trials; `v quote` at ten million; V2's 256-type-node limit; any behaviour of either tool on a platform other than Linux.

## Appendix: reproducers

Commands assume `v` is `.lake/build/bin/v` and `v2` is `greenfield/.lake/build/bin/v2`.

### G1. Work precedes admission

```
fn spin(word k) returns word steps infer {
  let t = k;
  repeat 300000000 { set t = t + 1; }
  return t;
}
pool steps 10 cells 10 frames 1 {
  array a;
  push a spin(1);
  drop a;
}
```

`v2 check FILE` does not finish in 60 s. With `repeat 100000` it prints `at 10 cells, need 500007 steps, only 9 available`. The original's equivalent, refused in 0.01 s:

```
pool steps 10 cells 10 slots 0 frames 1 {
  fn spin(word k) returns word steps infer {
    let t = k;
    repeat 300000000 { set t = t + 1; }
    return t;
  }
  draw 10;
  word r = spin(1);
  drop r;
}
```

### G2. Free loop visits

```
fn spin(word a) returns word steps infer {
  let x = a;
  repeat 10000000 { break; }
  return x;
}
pool steps 20 cells 2 frames 0 delivers ([1]) { array out; push out spin(1); drop out; }
```

`v2 check FILE` prints `verified steps=20 cells>=2 frames=0 stable_from=2 drops=[[1]]` after 12 s.

### G3. Header check

```
pool steps 40000 cells 8202 frames 0 {
  array big;
  repeat 4000 { push big 1; }
  array a12; array a11; array a10; array a9; array a8; array a7; array a6; array a5; array a4;
  reserve a12 4096 { fill a12 12; } else { }
  reserve a11 2048 { fill a11 11; } else { }
  reserve a10 1024 { fill a10 10; } else { }
  reserve a9 512 { fill a9 9; } else { }
  reserve a8 256 { fill a8 8; } else { }
  reserve a7 128 { fill a7 7; } else { }
  reserve a6 64 { fill a6 6; } else { }
  reserve a5 32 { fill a5 5; } else { }
  reserve a4 16 { fill a4 4; } else { }
  drop a12; drop a11; drop a10; drop a9; drop a8; drop a7; drop a6; drop a5; drop a4;
  drop big;
}
```

`v2 check FILE` prints `verified steps=40000 cells>=8202 frames=0 stable_from=12282` after 77 s. Replace the first line with `pool {` and it takes 0.01 s.

### G4. Nested ceiling

```
python3 -c "
P='(n+bits(n)+1)'
for _ in range(7): P='('+P+'*'+P+')'
print('fn f(mut array a) steps at_most '+P+' + 1 { for x in a { set x = x + 1; } }')" > polygen7.v2
v2 check polygen7.v2
```

Use `range(5)` and `range(6)` for the fast cases. Run it under a timeout and a memory limit.

### G5. Spurious "inconclusive"

```
pool {
  array a;
  repeat 600 { push a 1; }
  array b;
  reserve b 1 { fill b 2; } else {}
  drop a;
  drop b;
}
```

`v2 require FILE 100000 5` and `v2 explore FILE 0` print `inconclusive after 256 reservation changes`. `v2 verify FILE 100000 1537 0` prints `verified … stable_from=1537`.

```
pool steps 2000 cells 9 frames 0 {
  array a8; array a7; array a6; array a5; array a4; array a3; array a2; array a1; array a0;
  reserve a8 256 { fill a8 8; } else { }
  reserve a7 128 { fill a7 7; } else { }
  reserve a6 64 { fill a6 6; } else { }
  reserve a5 32 { fill a5 5; } else { }
  reserve a4 16 { fill a4 4; } else { }
  reserve a3 8 { fill a3 3; } else { }
  reserve a2 4 { fill a2 2; } else { }
  reserve a1 2 { fill a1 1; } else { }
  reserve a0 1 { fill a0 0; } else { }
  drop a8; drop a7; drop a6; drop a5; drop a4; drop a3; drop a2; drop a1; drop a0;
}
```

`v2 check FILE` prints `inconclusive after checking 9..265 cells, each run had a refusal`.

### G6. Stray token

```
proc mk() returns (word array out) { array out; push out 5; }
pool { call mk(); drop out; }
```

`v2 check FILE` prints `steps<=6 cells<=2 frames<=1`. Second case: in a copy of `greenfield/examples/codec.v2`, change line 4 to `for sample in 1 buf {`; the output is unchanged.

### G7. Wrong header

```
pool steps 4 cells 3 frames 0 {
  array a;
  push a 1;
  drop a;
}
```

`check`, `funding FILE 3`, `explore FILE 0` and `trace FILE 100 3 0` all print `at 3 cells, need 1 step, only 0 available`.

### G8. Static estimate

```
fn sq(mut array a) steps infer { for i in 0 .. len(a) { for j in 0 .. len(a) { } } }
pool {
  array a; push a 1; push a 2;
  call sq(a);
  drop a;
  array big;
  repeat 1000 { push big 0; }
  drop big;
}
```

`v2 check FILE` prints `steps<=1005021 cells<=3007 frames<=1`. `v2 funding FILE 4096` prints `minimum draw=4055 work=4055 cells=1537 frames=1`. `v2 check FILE 10000 4096 5` fails with `static estimate exceeds step limit 10000`; `v2 run FILE 10000 4096 5` succeeds. Each of the two estimators appears to be tight on one half of the program and about a million on the other, and the smaller is taken only for the program as a whole.

### G9. Replacement and relink

(a) Four files in one directory.

`buffered.vlib`:

```
export appendSamples;
proc appendSamples(array log, word count, word sample) returns ((array | array) log) {
  reserve log count upto 4 {
    fill log sample;
    set count = 1;
  } else {
    set count = ((((((count + 1) + 1) + 1) + 1) + 1) + 1) * 0;
  }
  if count { left log array; } else { right log array; }
}
```

`new.vlib`: the same, with the two assignments replaced by `set count = ((count + 1) * 0) + 1;` in the first block and `set count = 0;` in the `else` block.

`submit.vlib`: a copy of `greenfield/examples/log/submit.vlib`.

`client.v2`:

```
use "submit.vlib";

pool steps 31 cells 10 frames 2 delivers ([41,52,52,52,52], []) {
  array log;
  push log 41;
  array scratch;
  push scratch 9;
  call submitSamples(log, scratch, 52);
  drop log;
  drop scratch;
}
```

- `v2 check new.vlib --against buffered.vlib` prints `checked 1 procedure contracts including dispatch (data checked separately)`. The ceilings are `s+(34)` for the old provider and `s+(27)` for the new one.
- `v2 check client.v2` prints `verified steps=31 cells>=10 frames=2 …`.
- `v2 relink client.v2 buffered.vlib new.vlib` prints `relinked client: at 10 cells, need 1 step, only 0 available`.

(b) Four files in one directory.

`base.vlib`:

```
export bump, inc;
fn bump(word x) returns word steps infer { return x + 1; }
fn inc(mut array a) steps infer { for x in a { set x = x + 1; } }
```

`mid.vlib`:

```
use "base.vlib";
export twice, inc2;
fn twice(word x) returns word steps infer { return bump(bump(x)); }
fn inc2(mut array a) steps infer { call inc(a); call inc(a); }
```

`client.v2`:

```
use "mid.vlib";
pool steps 200 cells 8 frames 2 delivers ([5, 12, 22]) { array a; push a twice(1); push a 10; push a 20; call inc2(a); drop a; }
```

`base3.vlib`: `bump` and `inc` as in `base.vlib`, no `export` line, plus `fn twice(word x) returns word steps infer { return 0; }`.

- `v2 check base3.vlib --against base.vlib` passes.
- `v2 relink client.v2 base.vlib base3.vlib` prints `verified steps=200 cells>=8 frames=2 stable_from=8 drops=[[5,12,22]]`.
- Copy `base3.vlib` over `base.vlib` and run `v2 check client.v2`: `mid.vlib: duplicate function 'twice'`.

### G10. Branch order in kernel replacement

`old.vlib`:

```
export k;
fn k(mut array a, word w) steps infer {
  let x = w;
  set x = x + 1;
  if x { set x = 7; } else { for v in a { set v = x; } }
}
```

`new.vlib` is the same without `set x = x + 1;`. `old_sw.vlib` is `old.vlib` with the two blocks of the `if` exchanged: `if x { for v in a { set v = x; } } else { set x = 7; }`.

- `v2 check new.vlib --against old.vlib` prints `'k' price unproved (max(2, 3*n + 1) + 4 <= max(2, 3*n + 1) + 8)`.
- `v2 check new.vlib --against old_sw.vlib` is accepted.

### G11. Prover and range gaps in V2

Each line is a file for `v2 check`.

```
fn f(word x, word y) returns word steps infer ensures result == (x == y) { return y == x; }
fn f(word x) returns word steps infer ensures result == min(x, 15) { return min(15, x); }
fn f(word a) returns word steps infer ensures result == a { return a + 0; }
fn f(word a) returns word steps infer ensures result <= 7 { return a % 8; }
```

The first three print `'f' exact result unproved`; the last prints `'f' result bound 4294967295 exceeds 7`.

### G12. Raw type names

```
pool {
  array a;
  issue a 2;
  push a 3;
  drop a;
}
```

### G14. Expanded calls

```
proc f0(array a, word n) { reserve a n upto 4 { fill a 0; } else { } }
proc f1(array a, word n) { call f0(a, n); call f0(a, n); }
proc f2(array a, word n) { call f1(a, n); call f1(a, n); }
```

Continue the pattern to `f12`. `v2 check FILE` prints `in 'f12', pool exceeds 16384 operations`. Up to `f10` the ceilings grow linearly in the number of attempts (`steps<=s+(20477) cells<=2*s+12288`).

### O1. Bound growth in the original

```
fn scan(mut array a) steps infer { for x in a { set x = x + 1; } }
own fn f0(array, word n) returns array { reserve n; match { ready { fill 0; } refused {} } }
own fn f1(array, word n) returns array { call f0(n); borrow scan(); call f0(n); }
own fn f2(array, word n) returns array { call f1(n); borrow scan(); call f1(n); }
```

Continue the pattern. `v check FILE` with functions up to `f5` prints the eleven-digit coefficients quoted above; up to `f12` it is rejected.

### O2. Printed bound not declarable

```
own fn leaf(array, word n) returns array { reserve n; match { ready { fill 7; } refused {} } }
own fn two(array, word n) returns array prove { grant <= capacity + 6*n + 9; } { call leaf(n); call leaf(n); }
```

Without the `prove` clause, `v check` prints `also grant at_most capacity + 6*n + 9` for `two`.

### O3. Independent guards

```
fn f(word x, word y) returns word steps infer ensures result == x + (y == 0) + (y == 1) { let r = x; if y == 0 { set r = r + 1; } if y == 1 { set r = r + 1; } return r; }
```

Extend to ten guards (`y == 0` to `y == 9`) for the work-limit message.

### O5. Eight diagnostics

Twelve functions of the form `fn badK(word x) returns word steps infer ensures result == x { return x + 1; }` in one file. `v check` reports `bad0` to `bad7`.

### O6. Range analyses

```
fn a(word n) returns word steps infer ensures result == 1 { return n % 16 <= 15; }
fn b(word n) returns word steps infer ensures result <= 15 { return n % 16; }
fn c(word x) returns word steps infer ensures result == 1 { return 0 <= x; }
fn d(word x, word y) returns word steps infer ensures result == 1 { return x + y == y + x; }
```

`a` is accepted; `b`, `c` and `d` are rejected.

### O7. Unexecuted branch

```
pool steps 20 cells 4 slots 0 frames 0 {
  draw 20;
  array a;
  push a 7;
  if len(a) == 1 { drop a; } else { };
}
```

`v check FILE` exits 0. With `== 2` it prints `pool exited with live handle 'a'`.
