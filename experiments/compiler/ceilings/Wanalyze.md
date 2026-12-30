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
