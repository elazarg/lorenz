# V project review · 16 December 2026, evening

Reviewed: `main` at `704ef7f` together with the uncommitted work in the checkout (the whole `greenfield/` tree, the edited `README.md` and the edited CI workflow), frozen at 22:03. The live tree was still identical at 22:34.

This follows [the core language review](v-core-language-review-2.md) written against an 18:38 copy of the same tree. That document explains how the two checkers work and is not repeated here. Defect numbers G1 to G14 and recommendation numbers 1 to 7 refer to it.

## Verdict

The engineering is in better shape than it was this afternoon. The project around it has not kept up.

- **V2 absorbed the last review in three and a half hours.** Thirteen of the fourteen V2 defects are fixed and the fourteenth is now a documented distinction. Six of the seven recommendations have visible work behind them. The test suite, the axiom audit and the comparisons against the original checker pass, and the tree builds from nothing in 62 seconds.
- **The speed cost no soundness and two regressions.** A regression fuzz of several thousand programs against independent models found no false acceptance and no disagreement between commands. It did find an 845-byte program that `check` now takes 46 seconds to accept, and a new checker limit under which `check` prints a budget that no other command will run.
- **None of V2 is under version control.** About 22,500 lines exist only as untracked files in one working directory that several sessions edit at once. The CI badge is green for the original checker only.
- **The research question has no evidence for the language now being developed.** All fifteen author trials, the roadmap and the 21 documents under `docs/` describe the original language. V2 has no goal page, no trial, and gained three features this evening, each demonstrated by one family of examples.
- **Proofs still stop at the typed program.** The gap is narrower than it was, but the 1,687 lines that turn text into typed programs still carry no theorem, and no command cites the theorem that backs its answer.

What to do first: commit `greenfield/`, fix the two regressions, then stop adding features until V2 has a one-page goal and one frozen author trial.

## What the project is

V asks whether resource limits can be a compile-time property that composes: a library publishes a checked contract for steps, cells and frames, and a client can rely on it without reading the implementation. The roadmap states the research focus precisely. AI sessions write the programs, proofs and tests. The open question is whether an author can predict how contracts compose from the public rules alone, and whether a human reviewer can check a claim by working one example.

| Part | Size | Role | State |
| --- | --- | --- | --- |
| Original checker, `V/` | 225 modules, 35,400 lines of Lean, 1,186 theorems | The language of every trial and of `docs/` | Frozen at `704ef7f`. Last four CI runs green. |
| V2, `greenfield/` | 85 modules, 14,000 lines of Lean with the CLI, 527 theorems | Where new language work goes, per the edited README | Untracked. Passes its own suite locally. |
| `trials/` | 15 archived exercises | Evidence that an unfamiliar author can use the language | Original language only |
| `experimental/` | RV32, LLVM and seven other studies | Separate questions kept out of the checker | Original language only |
| `docs/` | 21 documents, 6,100 lines | Language reference, verification map, roadmap, evaluation protocol | No mention of V2 |
| V2 guides | 11 documents, 2,000 lines, 52 example files | One guide per feature | Checked against the binary in this review |

The whole history is four days old: 169 commits, the last at 16:30 today. `greenfield/` appeared in the checkout at 17:21.

## What changed since this afternoon

| | 18:38 | 22:03 |
| --- | ---: | ---: |
| Lean modules in `V2/` | 57 | 85 |
| Lean lines, library and CLI | 9,644 | 14,010 |
| Theorems | 351 | 527 |
| Example files | 41 | 54 |
| Test files and lines | 17, 2,302 | 23, 4,375 |
| Guide lines | 1,328 | 1,965 |

Three features arrived: procedure postconditions with public measures on sealed types, resumable handles with a price test (`if fits resume`), and a `portable` command that budgets a client against every conforming provider. A single [price table and grammar](greenfield/Prices.md) now covers all four notations.

### The fourteen defects

I re-ran every reproducer from the earlier appendix against the new binary.

| | Then | Now |
| --- | --- | --- |
| G1 | A rejected push evaluated 300 million iterations first | Refused in 0.02 s: `word evaluation exceeds 9 available steps` |
| G2 | Ten million free loop visits, 12 s | 0.02 s, same answer |
| G3 | A 687-byte header check took 77 s | 0.34 s, same answer |
| G4 | Nested ceiling comparison grew exponentially | 0.02 s at every depth: `step bound exceeds polynomial comparison work limit`. Depth 5, accepted before, is now left unproved. |
| G5 | `require` and `check` gave up after 256 reservation changes | Both conclude: least storage 1,537 cells; header verified, stable from 520 |
| G6 | A stray token was swallowed | `unknown owner type 'word'` |
| G7 | A wrong header disabled `funding`, `explore` and `trace` | All three answer; `check` reports the real shortfall |
| G8 | Estimate of 1,005,021 steps for a program needing 4,055 | 6,021 |
| G9 | `--against` and `relink` disagreed with a physical substitution | The duplicate-definition case is fixed: `relink` fails exactly as the substitution does. In the other case `--against` still accepts a provider that breaks the client's header. That is now the documented design: `--against` prints that concrete budgets are left to `relink`, and `relink` reports the true shortfall, 37 steps against 31. |
| G10 | Kernel replacement depended on the order of `if` arms | Accepted in both orders |
| G11 | Four easy exact claims and ranges unproved | All four proved |
| G12 | Diagnostics without line or readable type | `g12.v2:4: 'a' has type (pending \| array), expected array` |
| G13 | README miscounted the compatibility result | Now 75 of 75, split 64 inferred and 11 declared, and the probe prints the same |
| G14 | Procedure calls expanded; depth 12 exceeded 16,384 operations | Depth 20 checks in 0.03 s from cached bills |

### The seven recommendations

| | Recommendation | What was done | Strength |
| --- | --- | --- | --- |
| 1 | Decide which implementation is the language | The edited README sends new work to V2 and keeps the root build for comparison | Stated in one paragraph. Roadmap and `docs/` unchanged. |
| 2 | Bound the checker's own work | A fuel of 6,000,000 units per run or sweep, 250,000 per edit, 131,072 for polynomial comparison | Proved to agree with the reference run when it succeeds. It counts operations, and one operation can cost time proportional to an array's length, so it does not bound time (N1 below). |
| 3 | Close the gap between text and theorem | Index safety is now a theorem with no hypothesis. Nine per-command theorems speak about the parsed program. | Real for index safety. The command theorems are conditional and nothing in the CLI refers to them. |
| 4 | Make contracts the unit of linking | `portable` checks a client against every provider environment | The admission half is proved and is what the command evaluates. `relink` and `Prog.link_sound` are still not connected to any command. |
| 5 | Fix the V2 command layer | See the table above | Done, with two regressions (N1, N2) |
| 6 | Finish or relabel in the original | Nothing; the original is frozen | Open |
| 7 | One price table and grammar | `Prices.md` | Done. Every figure I checked matches the binary. |

## The good

- **The fixes I traced were made at the cause.** G14 went away because procedure calls now use cached bills, which is what recommendation 4 asked for. G1 and G2 went away because word evaluation is metered and loops stop at `break`, both proved equal to the reference run. G3, by the README's account, because a sweep reuses the prefix of a run that no larger pool can change. The regression fuzz saw nothing that behaves like a special case for a reproducer.
- **Index safety is settled.** `Loan.Func.index_safe` says that the exact program and initial state a kernel runs produce no out-of-range access, for every kernel, buffer and argument list. The hand-built kernel that read past its array this afternoon no longer type-checks, and seven further attempts fail the same decided check.
- **The documents can be executed.** Of 64 commands shown in the eleven guides and two example READMEs, 63 print what the text says. All 52 example files pass `check`. About 100 cited Lean names all exist and every link resolves.
- **The suite has layers that fail for different reasons.** Lean tests, per-defect regressions with pinned numbers, independent Python models for heaps, medians and spanning forests, differential runs against the original checker, 40 relational laws, and an axiom audit that covers private declarations and the CLI: 9,747 declarations, nothing beyond the three standard axioms. The whole of it runs in 21 seconds.
- **Scope is stated where a reader will find it.** The README says there is no separate source semantics, no proof of the loader, no machine cost model and no wall-clock guarantee. `--against` now prints what it leaves to `relink`.
- **The evaluation protocol for the original language is careful.** Separate designer, implementer and scorer; frozen binaries; faulty providers as controls; development material labelled apart from held-out trials. It is the part of the project that would be hardest to rebuild.
- **The new features held up against attack.** I offered the postcondition checker seven false promises (always succeeds, more room than was asked for, progress under a guard that a width limit defeats, a promise about a parameter after `n - 1` or a wrapping `n + 1`). The reviewers tried about ninety more by hand and 1,485 random procedure bodies, whose 1,858 accepted clauses were compared with what the procedures actually did at every pool size. For resumption, 927 random procedures were run against their published prices. Nothing false was accepted and no call exceeded its price.

## New findings

Each was reproduced at least twice; reproducers are in the appendix. N1 to N5 concern the binary, L1 to L3 the proofs.

| | Kind | Finding |
| --- | --- | --- |
| N1 | Hang, regression | Seventeen lines (845 bytes) of procedures that each call the previous one twice take `check` 45.8 s. Fourteen levels take 2.9 s and twelve take 0.25 s: time quadruples per level. The afternoon binary refused the file in 0.1 s. Call summaries removed the 16,384-operation cap that used to stop it. A buffer is a Lean `List` and a push appends to its end, which copies it, so 65,536 pushes cost time quadratic in the array's length. The 6,000,000-unit allowance counts each push as one unit. |
| N2 | Inconclusive, regression | The 250,000-step limit on one edit is applied to a kernel or stream call's worst-case ceiling, not to what the call does. For a pool that needs 2,840 steps, `check` prints `steps<=364807 cells<=1801 frames<=1`; `funding` and `run` answer `inconclusive: edit ceiling 361203 exceeds checker limit`; and `check` is inconclusive on a header that declares the very budget it printed. The afternoon binary answered all three. |
| N3 | Precision | The postcondition checker cannot use `trim`: `push a 1; trim a;` with `ensures a.spare >= a.spare` is unproved. |
| N4 | Document mismatch | A cancel procedure may not return its own handle, and the direct forms are rejected. A second sealed type wrapping the first is accepted, and the client can resume after cancelling. Accounting is unaffected. |
| N5 | Output | `explore` on a program whose first 1,028 sizes all fail for the same reason prints 1,028 one-size rows. |
| L1 | Statement weaker than the guide | `Parsed.substitute` is cited as proving that a replacement "fills the matching slots". That half is stated about the list of specifications passed in and type-checks with the list empty. The admission half is strong and holds under every provider environment. |
| L2 | Trusted record | `Edit.preflight`, added for the meter, is constrained by nothing. A hand-built edit can be refused although the reference semantics admits it, or pass the per-edit limit with a declared price of a billion. Not reachable from source text. |
| L3 | Guarantee about a model | The resumption guide's admission guarantee is proved for `Next.dispatch`, which source-level `resume(...)` does not go through. |

## The bad

### 1. V2 is not under version control

`git status` shows `?? greenfield/`. The 14,000 lines of Lean, 4,400 lines of tests, the guides and the examples are untracked files. The CI workflow already contains steps for `greenfield/`, but that edit is uncommitted too, so no CI run has ever built V2. The `pre-greenfield` tag the README points to exists only locally.

The consequences are concrete. There is no way to see what changed between 18:38 and 22:03 except by comparing against a copy I happened to keep. A regression cannot be bisected. Several sessions write to the same files with no record of who changed what. Another session extended the law suite I wrote two hours ago from 28 laws to 40, and the only trace of that is the file itself. One mistaken `git clean` or `git checkout .` ends the rewrite.

### 2. The direction documents describe a different language

The [roadmap](docs/Roadmap.md) is 541 lines: a goal, a five-row definition of version 0.1, and the results of 36 milestones in reverse order, all for the original language. Nothing under `docs/` mentions V2. Nothing under `greenfield/` says what V2 is for, what its 0.1 is, or what it deliberately leaves out. A reader who follows the README to the roadmap is handed the plan of the implementation the README has just said is no longer the target.

### 3. The research question has no evidence for V2

The stated question is whether an author can predict composition from public rules. The evidence is fifteen archived trials, all on the original language. V2 cannot replay them: its README reports that it checks 17 of 44 original libraries unchanged, and the owning-function syntax that seven of the fifteen trials use needs a port. So every claim of the form "a client can use this without reading the implementation" is, for V2, a design intention. The evaluation document itself says all existing material now counts as development material and that future trials need fresh tasks.

### 4. Features are outrunning their evidence

The project's own documents set two rules: defer a new construct until a client needs it, and test a general rule in at least two unrelated programs before promoting it. This evening's features do not meet the second. `measure` appears in two example files, both in the batch family. `if fits` appears in one. The precision of the postcondition checker follows the same example: it proves the batch library's retry, and it cannot prove that `push a 1; trim a;` leaves at least as much spare room as before, or that two pushes and a trim leave one spare slot. Both are true for every array. Nothing is unsound here, and the guide warns that "cannot prove ensures" can mean missing information, but the checker's reach was set by one program.

### 5. Proofs stop at the typed program

- **The elaborators carry no theorems.** Ten modules, 1,687 lines, turn text into typed programs: `Loan` (431), `Modules` (211), `ScalarParse` (190), `Measure` (169), `Stream/Parser` (163), `Scalar` (159), `Variant` (142), `Project` (122), `Visit` (56), `Diagnostic` (44). `Measure.lean` is new and gives the text of an `ensures` clause its meaning. A wrong path resolution there would make a true theorem about the wrong clause.
- **The command theorems are conditional and uncited.** `SourceClaims.lean` has nine, one per command, each of the form "if the check the command computes returned true, then the property holds of the program this file parsed to". They are correct and they are the right shape. `Main.lean` refers to none of them, so the correspondence between a printed line and a theorem is established by reading both. `price`, `next`, `relink` and library `check` have no such theorem.
- **Replacement is proved for admission only (L1).** `Parsed.substitute` proves that a client accepted by `portable` is admitted under every provider environment. Its other half, that the replacement fills the client's call sites, is stated about the list of specifications passed in, with no hypothesis tying that list to the client's imports; it type-checks with both lists empty. `relink`, the command people will actually use after changing a provider, re-elaborates and re-checks with no theorem behind it.
- **A primitive is still a trusted record (L2).** The hand-built pair of edits with identical prices and receipts and different data (`[[1,2,3]]` against `[[7,7,7]]`) still compiles. The new meter added one more unconstrained field: a hand-built edit whose `preflight` answers false is refused with a definite message although the reference semantics admits it, and one that answers true passes the per-edit limit with a declared price of a billion. Neither is reachable from source text, because the elaborator wires the proved meter. It is the same gap as before: what the elaborator emits is trusted to be well-formed.
- **The resumption guarantee is proved about a model of the call (L3).** The guide cites `Next.test_admits` and `Next.dispatch_sound` for "a positive test guarantees admission under any implementation". Both are about `Next.dispatch`, a Lean definition of the call. Source `resume(...)` is elaborated by a separate private function in `Pool.lean` as an ordinary procedure call, and no theorem says the two agree. Only a Lean test goes through `Next.dispatch`.

### 6. The fix cycle has no regression net of its own size

Both regressions came out of fixes for this afternoon's findings. N1 is the fix for G14 meeting an array representation that was always quadratic. N2 is the fix for G1 applied to the wrong quantity. The suite did not notice either, for two reasons. No test asserts how long the checker may take on a small input, although this afternoon's review found four such inputs and the review of 15 December found one. And the large random comparisons against independent Python models that backed each review live in reviewers' scratch directories; the two comparisons in the repository run 72 and 80 cases.

### 7. The library carries its own demonstrations

Five hand-built models (`Booking`, `Codec`, `Ingest`, `Retry`, `SampleLog`) account for 1,011 lines and 66 of the 527 theorems, with a 98-line driver. Three example files are embedded in the binary. The CLI has six subcommands (`booking`, `log`, `ingest`, `ingest-early`, `codec`, `guarantee`) that exist to print those demonstrations. They were scaffolding for the rewrite and now sit beside the language in the import graph and the usage text. Smaller debris from the same speed: `NextTest.lean` is production code, five definitions are named `allowance`, and at least eight theorems are used by nothing.

### 8. Review capacity is the scarce resource and nothing is budgeting it

The research focus says a human reviewer should be able to work through an example and inspect the assumptions. The repository now holds 49,000 lines of Lean and about 1,700 theorems written in four days, and every review of it so far, this one included, was written by an AI session. The original language has a [verification map](docs/Verification.md) that tells a reviewer which statement backs which claim. V2 has a "What Lean checks" section in its README and nothing that says which twenty definitions a person must read to trust the rest.

### Smaller points

- No licence file.
- `Prices.md` says a computed reservation width is "clamped to its declared limit". `Pool.md` says a width above the limit takes the refusal branch, and the binary agrees with `Pool.md`: `claim(a, 5)` under `upto 3` attempts no reservation.
- `Source.md` line 69 lists the buffered sample log's concrete cells as 9. `run` reports a peak of 7; 9 is the pool size passed in. The README shows 7 for the same program.
- `reserve a 3 { … }` charges one step for its literal width and `issue a 3;` charges none. `Prices.md` says only that a literal width "can" lower directly. (Reported by a reviewer; not re-run.)

## Recommendations, in order

1. **Commit `greenfield/` tonight.** Commit the tree, the workflow and the README, and push the `pre-greenfield` tag with them. Everything the workflow's new steps run passed in the snapshot. From then on, one commit per feature or fix, so the next review can read a log instead of comparing snapshots.
2. **Fix N1 and N2, and add the two nets that would have caught them.** For N1, store buffer contents in an `Array` so that a push does not copy, or charge the allowance by words touched. For N2, apply the edit limit to metered work, as is already done for word expressions, and never print a budget that the other commands refuse. Then add a wall-clock ceiling to every test input, and move a seeded, time-boxed fuzz against the Python models into `greenfield/tests`.
3. **Freeze V2's feature set until it has a goal page and one trial.** The goal page is one screen: what V2 is for, the five 0.1 commitments restated for it, and what stays in the original. The trial follows the existing protocol with a fresh task, a frozen binary, the public guides only, and a faulty provider as control. Its result decides what the next feature is. This is the project's own method; V2 has not been put through it yet.
4. **Write the V2 verification map and make the CLI point at it.** For each command: the theorem, its hypotheses, and what is left to the elaborator. Then close the cheapest gaps it exposes, in this order: a theorem or an exhaustive test for `Measure.lean`; a statement of `Parsed.substitute` that mentions the client's own call sites; agreement between the elaborated `resume` call and `Next.dispatch`; a theorem for `relink`.
5. **Hold postconditions and resumption to the two-programs rule.** Write one unrelated library for each before extending either. N3 is a good first test of whether the fact checker's limits matter to a real client.
6. **Move the demonstrations out of the library.** Put the five models and the embedded examples behind one `demo` command or in a separate target, and delete the theorems and definitions nothing uses.
7. **Mark the original as archived, and say what it is still the authority for.** A banner on `docs/` and the roadmap, plus one sentence each for the trials, the RV32 and LLVM studies, and the features V2 does not have (pipes, terminals, task slots). Move the 36 milestone results to a history page.
8. **Add a licence.**

## What was run

Everything below ran against the 22:03 snapshot, not the live tree, and nothing in the repository was modified.

| Check | Result |
| --- | --- |
| `lake test` in `greenfield/` | Pass, 20.6 s: 6 Lean test files, 13 Python files, 40 laws |
| `lake env lean tests/Audit.lean` | 9,747 declarations in 87 modules, standard axioms only |
| Search for `sorry`, `native_decide`, `axiom`, `unsafe`, `partial def`, `implemented_by`, `extern` | None |
| `differential.py`, `arrays.py`, `loan_compat.py --strict` | 40 codec calls and 32 pool configurations match; 80 array pools match; 75 of 75 kernels accepted |
| Build from an empty `.lake` | 62 s, 844 MB peak for the largest process, 266 jobs |
| Reproducers G1 to G14 | Thirteen fixed, G9 as tabulated |
| Documented mutations of the batch and drain examples | Behave as the guides say |
| 13 postconditions of my own, 7 of them false | No false one accepted; 2 of the 6 true ones unproved |
| Documentation audit (a reviewer; I re-ran its one mismatch) | 63 of 64 commands, 52 of 52 examples, all cited names |
| Proof audit (a reviewer; I recompiled its four scratch files and checked its structural claims) | As described under "Proofs stop at the typed program" |
| Regression fuzz and feature attack (a reviewer; I re-ran its four findings) | No false acceptance and no disagreement between commands. Its counts: 157 named pools against a Python model in 22,566 calls, 97 structural pools, 2,785 `compare` runs, 2,967 replacement pairs, about 700 helpers, 701 kernels, 1,236 streams, 8,074 mutants of the new examples. Findings N1, N2, N4, N5. |
| Original checker | Not re-run. Unchanged since `704ef7f`, where its suite, audit and replay passed earlier today and CI is green. |

Not done: no trial was run on V2, no trial program was ported to V2, the reviewers' fuzz campaigns were not repeated by me, and the clean build was not repeated on a second machine.

## Appendix: reproducers

`v2` is `greenfield/.lake/build/bin/v2`.

### N1. Seventeen lines, 46 seconds

```
python3 -c "
L=['proc f0(array a) { push a 1; }']+['proc f%d(array a) { call f%d(a); call f%d(a); }'%(i,i-1,i-1) for i in range(1,17)]
print('\n'.join(L)); print('pool steps 400000 cells 131073 frames 17 { array a; call f16(a); drop a; }')" > chain16.v2
v2 check chain16.v2
```

Prints `verified steps=400000 cells>=131073 frames=17 stable_from=131073` after 45.8 s. Run it under a timeout.

### N2. A budget only `check` accepts

```
fn k(mut array a, word go) steps infer { if go { for i in 0 .. len(a) { for j in 0 .. len(a) { } } } }
pool {
  array a;
  repeat 600 { push a 1; }
  call k(a, 0);
  drop a;
}
```

- `v2 check FILE` prints `steps<=364807 cells<=1801 frames<=1`.
- `v2 funding FILE 100000` and `v2 run FILE 1000000 100000 5` print `inconclusive: edit ceiling 361203 exceeds checker limit of 250000 steps`.
- Change the header to `pool steps 364807 cells 1801 frames 1 {` and `v2 check FILE` prints the same message.
- The afternoon binary printed `minimum draw=2840 work=2840 cells=1537 frames=1` and verified the header.

### N3. True postconditions the checker cannot prove

```
export f;
proc f(array a) returns (array a) ensures a.spare >= a.spare { push a 1; trim a; }
```

```
export grow;
proc grow(array a) returns (array a) ensures a.spare >= 1 { push a 1; push a 2; trim a; }
```

Both print `cannot prove ensures …`.

### N4. Resuming after cancel through a wrapper

`wrap.vlib`:

```
export T, U, start, r, c, back;
linear T = array resume r cancel c;
linear U = T;
proc start(array a) returns (T a) { seal a as T; }
proc r(T t) returns (array t) { open t; }
proc c(T t) returns (U t) { seal t as U; }
proc back(U t) returns (T t) { open t; }
```

`client.v2`:

```
use "wrap.vlib";
pool { array a; push a 7; call start(a) as (job); cancel(job) as (job); call back(job) as (job); resume(job) as (a); drop a; }
```

`v2 check wrap.vlib` accepts. `v2 trace client.v2 100 16 4` prints `grant=9 work=9 cells=2 frames=1`. With `proc c(T t) returns (T t) { }` instead, `check` prints `cancel procedure 'c' cannot return 'T'`.

### N5. One row per size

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

`v2 explore FILE 0` prints 1,030 lines, of which 1,028 read `need 1537 cells`.

### L1. `Parsed.substitute` with nothing substituted

```lean
import V2
open V2 V2.Static V2.Store V2.Named

example {root : Modules.Project} (p : Parsed root) (b : Budget)
    (ok : p.block.portableCheck b = true) :
    ∀ n, b.cells ≤ n →
      (p.block.link (Providers.select [])).admit sem () { b with cells := n } =
        some ((p.block.link (Providers.select [])).run sem () n) :=
  (p.substitute b ok (impl := []) (spec := []) rfl).2
```

### L2. An edit whose preflight disagrees with the semantics

```lean
import V2
open V2 V2.Static V2.Store

def mk (price : Nat) (pre : Bool) : Edit .unit .unit where
  apply := id
  same _ := rfl
  price _ := price
  mono _ := Nat.le_refl _
  actual _ := 0
  paid _ := Nat.zero_le _
  formula := .lit price
  agrees _ := rfl
  preflight := some fun _ _ => pre

def deny : Block unitSize unitSize := .prim (.edit (mk 5 false))
def allow : Block unitSize unitSize := .prim (.edit (mk 1000000000 true))

def verdict (p : Block unitSize unitSize) (steps : Nat) : String :=
  match Evaluate.run p.code () 0 (some steps) Evaluate.allowance with
  | .ok r => s!"ok, checker fuel spent {Evaluate.allowance - r.left}"
  | .error e => e

example : (deny.code.admit sem () ⟨4,0,0⟩).isSome = true := by decide
#eval verdict deny 4    -- "word evaluation exceeds 4 available steps"
#eval verdict allow 3   -- "ok, checker fuel spent 4"
```

### Document points

- `Prices.md`, "Reading a charge": "A computed width is evaluated and clamped to its declared limit." With `examples/batch/ticket.vlib`, a pool that calls `claim(a, 5)` (limit 3) traces no reservation and takes the refusal arm.
- `Source.md` line 69: `v2 run examples/sample-log-buffered.v2 33 9 2` prints `grant=33 work=33 cells=7 frames=2`.
