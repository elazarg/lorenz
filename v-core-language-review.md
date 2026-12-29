# Review of the V core language

Reviewed at commit `32f4e36` on `main`, 16 December 2026. Read-only review: nothing in the repository was changed.

**Verdict:** the checker is trustworthy for what it claims, but V is not yet one language. No accepted program broke a printed bound or produced a wrong result in about 1,000 hand probes and 17,000 randomized comparisons against independent models. The real weaknesses are in the design: five separate sub-languages, an array layer that is a catalogue of recognised shapes, uneven proof coverage, and several scalability cliffs.

"Core language" is read two ways here and both are covered: the library language in `docs/Language.md` as implemented in `V/`, and the typed core IR in `V/Core.lean`. Not reviewed: `experimental/`, the trial contents, and the pipe and terminal drivers. The ownership modules were read mostly in outline and tested black-box.

## What it does and why

- **Purpose:** V rejects a function at compile time for being too expensive. It bounds abstract steps, live cells and call frames, and prints the bound as the function's interface (`encode … steps at_most 9*n + 1`).
- **Rationale:** AI authors write programs and proofs; a human reviewer checks a printed contract instead of the code. A caller pays a grant up front and gets the unused part back, so cost becomes a checkable interface property.
- **Size:** about 30,600 lines of Lean 4.37 in 191 modules with 704 theorems and no external dependencies. Git history shows 151 commits over four days.

## How it works

- **Proof-carrying compilation:** each checker elaborates syntax into a Lean function bundled with a proof of its bound, so a successful check is the soundness argument.
- **Cost algebra:** bounds are polynomials in `n` and `bits(n)` with a verified normal form. Comparison is coefficientwise, so it is sound but incomplete.
- **Five layers, each with its own grammar and checker:**
  - register machine, about 2.4k lines
  - word functions, about 2.4k
  - array functions, roughly 10k
  - owning functions, about 8.7k
  - closed pools, about 4.2k
- **`V/Core.lean`:** 163 lines. It holds a cost model (a function returning a value and a tick count), a typed program GADT with six constructors (primitive, call, seq, fork, branch, loop), and `Code`, which pairs an executable with its program and a proof that they agree.

## The good

- **No proof gaps:** there is no `sorry`, custom axiom or `native_decide`. The axiom audit passes on 18,753 declarations.
- **Word layer is proven end to end:** `WordSource.guarantees` relates a successful compile to an independent 32-bit source semantics. It covers termination, steps within budget, the result cap and the declared result formula.
- **Bounds are tight and failures are explained:** tightening `5*n + 5` to `5*n + 4` is rejected with a counterexample at `n=0`.
- **Admission precedes work:** a 1.5-billion-step call is rejected in 0.04 s without running. Refusals leave the destination unchanged in every probe.
- **Declared bounds are real interfaces:** a function declared `100*n + 100` makes callers reserve 300, spend 7 and get 293 back. `check --against` enforces provider replacement.
- **Honest docs and strong test rig:** `docs/Verification.md` lists what is not proven. Doc snippets are compiled, 97 saved traces match, and the archived trials replay.
- **Robust CLI:** a 1,500-mutant fuzz over `examples/library` produced no crash, hang or panic.

## The bad

1. **It is five languages.** `docs/Design.md` describes the register machine, which is now a side experiment, while `docs/Language.md` describes something else.
2. **The array layer is a catalogue of shapes.** `ArrayStmt` has 21 special-purpose constructors, and 151 of the 460 distinct error strings are shape restrictions. Ordinary programs are rejected until rewritten:
   - Nested `for x in a { for y in a … }` is not allowed.
   - A second `try reserve` in one function is not allowed.
   - `repeat e` with a word bound is not syntax.
   - `if x % 2 == 0 { emit … }` must be split into a `set` and a comparison with a literal.
   - A counted cursor is not a word, so a dot product needs two `if index` probes per element (`19*n + 12`).
   - A read-only single-array function must still declare `mut array`.
   - `let` is not allowed inside a loop body, and `call f(a, k) into p` needs `p` declared beforehand.
3. **The core IR is not the core.** `Core.lean` models pure functions only. Word functions and straight-line counted array blocks lower into it; streams, owners and pools bypass it.
4. **Proof coverage is uneven.** Owners and pools have no independent semantics. Their soundness theorem says the implementation keeps its own ledger invariants, so the implementation is the specification.
5. **Pool checking is concrete execution.** `if len(a) == 1 { drop a; } else { }` passes while the same program with `== 2` is rejected at exit. Linearity and funding are checked only on the path taken; this is documented.
6. **Ownership syntax is positional.** `first { … } second { … }` and `reorder` are hard to follow, which works against the human-reviewer goal. The roadmap admits this.
7. **The expression language is thin.** There are no bitwise, shift or logical operators and no hex literals. Comparisons do not chain, `x / 0` is silently 0, and `select` charges both arms.
8. **The exact-result prover is brittle.** It hits its work limit on 4,000 straight-line assignments or 18 sequential `if`s, and it does not treat `==` as symmetric.
9. **Diagnostics are coarse.** Checker errors point at the function line, and only the first error per file is reported.
10. **No separate compilation.** Linking flattens the whole program.
11. **Steps are abstract.** Nothing in the core ties them to machine cost.

## Confirmed defects

All are in unverified glue (lexer, printer, CLI) or in checker performance; none is in a proven component. Each was re-run independently after the background reviewers reported it.

| # | Defect | Evidence |
|---|---|---|
| 1 | With CR-only line endings a `//` comment swallows the rest of the file | A library silently loses a function, exit 0 |
| 2 | Bound coefficients grow doubly exponentially along a call chain, with no cap | Chain depth 17, 18, 19 takes 3 s, 14 s, 49 s |
| 3 | A shared type graph inside a product is compared structurally | 26 levels take 3.9 s against 0.01 s outside a product |
| 4 | Stack overflow abort on 5 million nested parentheses | Exit 134, the only non-0/1 exit found |
| 5 | The pool-call `word` marker is position-dependent | `call addw(a, x, 2)` gives "unknown stream function"; `call addw(a, 2, x)` is accepted |
| 6 | The prover rejects true claims by operand order | `ensures result == (x == y)` fails for `return y == x` |
| 7 | `v trace` labels a `short` refusal as `full` | `V/Transfer.lean:107` |
| 8 | Superlinear costs | 200,000-digit literal 4.2 s; 400 word locals in an owning function 7.3 s; `v quote` on a batch at length 10 million 11 s |
| 9 | Misleading or unlocated diagnostics | A declared reader-taking function is reported as "unknown array function"; some errors have no line |

- **Defect 2:** a reviewer also saw 3.4 GB of memory at depth 30; that run was not repeated.
- **Defect 3:** `docs/Ownership.md:798` advertises forty nested types. That holds only outside a product.
- **Minor, also reproduced:** `owners` labels expire silently after a bare `borrow f();`, the CLI accepts `1_0`, `9cells` lexes as two tokens, `v compare` prints Lean constructor names, and a `with_words` bound is ambiguous when a word parameter is named `n`.

## Recommendations, in order

1. **Pick one language.** Make word, array and owning functions the language; move the register machine out and rewrite `docs/Design.md` to match.
2. **Grow `Core.lean` into the real core.** Add state, arrays and refusal, then lower the array forms into it. One adequacy theorem then replaces per-form proofs, and the shape catalogue can shrink to compositional constructs.
3. **Give owners and pools an independent semantics**, as the word layer has.
4. **Make pool checking static per branch**, or present pools as scenario runs.
5. **Fix the cliffs:**
   - Share type nodes in `Port` equality, as `V/Replacement.lean` already does.
   - Widen or cap coefficient growth along call chains.
   - Treat `\r` as a line end.
   - Bound literal length before building the number.
6. **Improve the surface:** named owner components, bitwise operators, per-statement error locations and more than one error per run.

## What was run

- `lake build` was up to date and `lake test` passed in 1m34s.
- `lake env lean tests/Audit.lean` passed (18,753 declarations, standard axioms only).
- `bash tests/replay.sh` passed in 2m39s.
- A 1,500-mutant fuzz of `examples/library`: 1,486 rejected cleanly, 14 accepted, no crash.
- Three background reviewers covered arrays, ownership, and parser/pool/words. Their randomized comparisons against independent Python models: about 4,500 array traces, 6,880 owning-function pools, and about 5,560 word, contract and pool programs, with zero mismatches.

## Appendix: minimal reproducers

`v` is `.lake/build/bin/v`. Library imports must be relative, so run each from the directory holding the file.

**1. CR-only line endings**

```sh
printf 'fn one(word x) returns word steps infer { return x + 1; }\r// helper below\rfn two(word x) returns word steps infer { return x + 2; }\r' > cr.vlib
v check cr.vlib     # lists only `one`, exit 0; with \n it lists `one` and `two`
```

**2. Call-chain coefficient growth**

```v
own fn f0(array, word n) returns array { reserve n; match { ready { fill 0; } refused {} } }
own fn f1(array, word n) returns array { call f0(n); call f0(n); }
own fn f2(array, word n) returns array { call f1(n); call f1(n); }
own fn f3(array, word n) returns array { call f2(n); call f2(n); }
```

`v check` prints capacity coefficients 3, 15, 255 for `f1` to `f3`, that is 2^(2^i) - 1. Continue the pattern to `f19` for the 49 s case.

**3. Shared type graph inside a product**

```v
linear T0 { A(array); }
linear T1 { A(T0, T0); }
linear T2 { A(T1, T1); }
// … continue to T26
own fn f(T26, T26) returns (T26, T26) {}
```

Check time roughly quadruples per two levels: 0.29 s at 22, 1.05 s at 24, 3.88 s at 26.

**4. Deep nesting abort**

```sh
python3 -c "d=5000000; open('deep.v','w').write('pool steps 100 cells 2 slots 0 frames 0 {\n draw 100;\n word r = ' + '('*d + '1' + ')'*d + ';\n drop r;\n}\n')"
v check deep.v      # Stack overflow detected. Aborting. (exit 134, about 1.7 GB RSS)
```

**5. Position-dependent `word` marker**

```v
pool steps 100 cells 6 slots 0 frames 1 {
  fn addw(mut array a, word x, word y) steps infer { for e in a { set e = e + x * 10 + y; } }
  draw 100; array a; push a 1; word x = 4;
  call addw(a, x, 2);
  drop a; drop x;
}
```

`v trace` reports `unknown stream function 'addw'`. Changing the call to `call addw(a, 2, x)` is accepted and runs correctly.

**6. Prover operand order**

```v
fn f(word x, word y) returns word steps infer ensures result == (x == y) { return y == x; }
```

`v check` reports `cannot prove result == (x == y) (derived (y == x))`. The same happens for `ensures result == (x != 0)` with `return 0 < x;`, while `return x > 0;` is accepted.

**7. `short` printed as `full`**

```v
pool steps 200 cells 20 slots 0 frames 1 {
  fn tally(mut array report, array l, array r) steps infer {
    state t { count = 0; }
    for x in l, y in r prefer x <= y as item { set t.count = t.count + 1; }
    commit report(t.count);
  }
  draw 200;
  array report; push report 7; pop report;
  array l; push l 1;
  array r; push r 2;
  call tally(report, l, r) else { };
  drop report; drop l; drop r;
}
```

`v check` describes the exit as `on short unchanged`; `v trace` prints `call tally(report, l, r) -> full`.

**9. Misleading "unknown" diagnostic**

```v
fn st(mut array d, array s) steps infer { for x in s { emit d x; } }
fn g(mut array a) steps infer { call st(a, a); }
```

`v check` reports `unknown array function 'st' (calls require an earlier declaration)`, although `st` is declared on the previous line. The real rule is that the helper must be a single-array function.

The reviewers' full probe sets are under `~/.cache/claude-tmp/claude-1000/s/117104362329/scratchpad/` in `agentA`, `agentB/final` and `agentC/report`. That directory can be cleared on reboot.
