# What does Wanalyze return for these binaries?

Compare the public implementation from
[Shortt et al.](https://systemf.epfl.ch/etc/vstte2025/preprints/Bounding%20the%20Execution%20Cost%20of%20WebAssembly%20Functions.pdf)
with our experiment. This is a test on known programs used to develop
the proofs. It cannot establish which method generalizes better.

## Protocol before running the comparison

- Use the [upstream snapshot](https://github.com/jsCarleton/wanalyze/tree/2152d838d7b27e23a72c9d2084feeeab7e83b7cd)
  unchanged. Build with OCaml 5.4.0, Dune 3.25.0, Core v0.17.2,
  Core_unix v0.17.1 and ppx_jane v0.17.0. Use the executable and
  whole-module invocation in `runtests.sh`.
- Require a byte match with the upstream `bubble_sort-func6.costs`
  from the included `bubble_sort.wasm`. This is a positive control
  for the build, the command and the output selection.
- Run once per distinct module in the [original records](../../review/ceilings/primary.jsonl)
  using copies. Allow 60 seconds per module, including the control.
  Use the exported function index for `run` from WABT.
- Report timeouts, exceptions and missing files. For a returned
  `.costs` file, inspect for infinite terms and symbolic iteration
  counts (`N`), then read what information is still required to make
  a deployment decision. A recurrence can be valuable even if it
  needs further work. Don't evaluate it at one convenient input or
  treat a symbolic expression as failure.
- Keep separate the ability to extract a cost expression, a finite
  maximum for all admitted arguments and a machine-checked proof.
  Don't rank instruction numbers from different charging rules.

From a Dune build of that snapshot in `$upstream`, run these commands
at the Lorenz root with the [original toolchain](../../review/suppliers/PIN.md).

```sh
tool=experiments/compiler/ceilings
work=$(mktemp -d)
(cd "$upstream" && dune build src)
node "$tool/subjects.mjs" "$work/modules"
python3 -B "$tool/wanalyze.py" "$upstream/_build/default/src/wanalyze.exe" \
  "$upstream/test_cases/bubble_sort/bubble_sort.wasm" "$work/modules" "$work/results"
```

The [driver](wanalyze.py) checks the control input, control output and
all twelve original module hashes. The temporary results directory
retains the full logs and expressions for inspection.

## Observations

The control matched the upstream expression byte for byte. **All ten**
distinct modules returned expressions for `run`. None timed out,
exited abnormally or contained an explicit infinity. All ten contain
symbolic loop counts. Each payment expression also references the cost
of an import. The result is useful information about the program.
A host still has to turn it into a number valid for the whole contract.

| Distinct guest | Occurrences of `N` | Wanalyze time for `run` (ms) |
| --- | ---: | ---: |
| Payment 1 | 20 | 7.279 |
| Payment 2 | 20 | 5.150 |
| Payments 3 and 4 | 18 | 5.227 |
| Payment 5 | 7 | 5.396 |
| Payment 6 | 6 | 5.393 |
| Payment 7 | 20 | 5.699 |
| Payment 8 | 20 | 5.806 |
| Frame 1 | 4 | 0.925 |
| Frame 2 | 4 | 0.660 |
| Both warehouses | 6 | 4.037 |

Occurrences include repeats on different paths. They count neither
distinct loops nor unresolved bugs. Times come from the tool's
[per-function timer](https://github.com/jsCarleton/wanalyze/blob/2152d838d7b27e23a72c9d2084feeeab7e83b7cd/src/wasm_print.ml#L352-L429)
in one pass and exclude startup and parsing the module. The
[Lean times](README.md#recheck-the-comparison-corpus) include loading
and checking the theorem. Those measurements answer different questions.

### What remains to prove

In frame 1 the expression identifies two advances through the payload.
A one-word advance costs 31 and a two-word advance costs 45 in this
expression. This suggests leaving 31 per remaining word. That pays for
a mixture of the two. The argument also needs to cover short malformed
inputs where unsigned subtraction of the two terminator words could
wrap. We check the paths to the loop as well as each transfer inside it.

On the warehouse, the expression captures the dependence on the
number of rows and a separate count for the hold list. A bound on the
first argument alone leaves another argument arbitrary. The guard in
the compiled module matters. We use it to prove that a loop body can
only be reached with at most 128 holds.

The [implementation of `N`](https://github.com/jsCarleton/wanalyze/blob/2152d838d7b27e23a72c9d2084feeeab7e83b7cd/src/sb.ml#L618-L631)
records variables, a condition, entry expressions and updates. We
examined the files produced by the public executable. We did not
supply a second recurrence solver, infer that every term is hard to
solve, or test every analysis discussed in the paper.

**Decision.** Count existing symbolic extraction as a baseline.
The part to justify in Lorenz is proving that a proposed amount
pays for every path on the exact bytes under an agreed meter. Until
we can meet [a host's entry and accounting requirements](Host.md),
these ten proofs establish feasibility on a restricted corpus.
