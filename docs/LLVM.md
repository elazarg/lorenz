# Asking LLVM for a word implementation

Can a compiler find a way to meet a resource limit that Lorenz's own search
misses? In [affine.lorlib](../examples/compiler/affine.lorlib) the two products
`x * 3 + x * 5` wrap modulo 2³². The implementation of `cancelScale`
subtracts `x << 3` and adds seven. The high bits lost by the shift are
exactly the high bits lost by wrapping the products and sum.

After `lake build`, use Python 3 and LLVM with the WebAssembly backend.
The [generator](../tools/llvm_word.py) defaults to `opt-21` and `llc-21`.
`--opt` and `--llc` select alternative executables. Node can run the result.

```sh
lorenz=.lake/build/bin/lorenz
src=examples/compiler/affine.lorlib
out=$(mktemp -d)
"$lorenz" target "$src" --word cancelScale
python3 -B tools/llvm_word.py "$src" cancelScale "$out/fold.wasm" --ops 2 --result 7
"$lorenz" certify "$src" "$out/fold.wasm" --word cancelScale --ops 2 --result 7
node tools/run.mjs "$out/fold.wasm" 4294967295
python3 -B tools/llvm_word.py "$src" scaleEight "$out/scale.wasm" --ops 4
node tools/run.mjs "$out/scale.wasm" 4294967295
```

Observed with LLVM 21.1.8 and the six [target costs](Compiler.md#choose-a-target-budget).

| Function | Lorenz steps | Built-in best ops | LLVM ops | LLVM bytes | Certified result ceiling |
| --- | ---: | ---: | ---: | ---: | ---: |
| `scaleEight` | 8 | 8 | 4 | 41 | 4294967295 |
| `cancelScale` | 14 | 14 | 2 | 38 | 7 |

The first call prints 7. The second prints 4294967288. LLVM found a
shift and a constant return, respectively. Lorenz's built-in search alone
missed both operation limits and the second result ceiling. Both solver
queries apply to **every** input. Trying `--result 6` on `cancelScale`
fails before the file is created. The Lorenz source price stays the same.

## Recovering a source promise

Add `--suggest` to the LLVM command, or ask the checker to read an
existing module. With the files from the first example, run

```sh
"$lorenz" certify "$src" "$out/fold.wasm" --word cancelScale --suggest
```

The final two lines are ordinary Lorenz source.

```v
ensures result == 7
ensures result <= 7
```

The first clause commits future implementations to the same result for
every input. Add it only if that is part of the intended interface.
The second publishes a ceiling usable directly in a caller's arithmetic.
The checker never edits your file. If the function already has a result
clause of the same kind, review the suggestion as a replacement.

[feedback.lorlib](../examples/compiler/feedback.lorlib) adopts these
clauses and adds a caller. Check it in a fresh process. This part
requires only Lorenz.

```sh
src2=examples/compiler/feedback.lorlib
"$lorenz" check "$src2"
"$lorenz" price "$src2" successor 0
"$lorenz" target "$src2" --word cancelScale --ops 2
```

The caller proves eight. The original helper still costs fourteen
source steps. Its checked public formula gives the compiler another
candidate that meets the two-instruction limit. In
[the round-trip test](../tests/feedback.py), this rebuild reproduces
the same 38 bytes after the external module is deleted. Changing either
the formula or one of the multipliers breaks the proof.

[Suggestion recovery](../Lorenz/Wasm/Suggest.lean) renders the decoded term,
parses it with the ordinary expression grammar and checks it against the
function body with only public callee facts. A successful linked build
can still lack a usable public formula. Requesting `--suggest` then fails
without writing a file. Omitting it leaves linked validation available.

## Selecting an implementation under two limits

A different optimization can cost more instructions and save control
depth. With `shiftWord(value, position)`, Lorenz requires zero whenever
`position` is 32 or larger. The default Lorenz lowering spends at most eight
WebAssembly operations with one conditional. LLVM supplies an eager
selection in nine operations with zero conditional nesting.

```sh
fields=examples/compiler/fields.lorlib
python3 -B tools/llvm_word.py "$fields" shiftWord "$out/shift.wasm"
"$lorenz" target "$fields" --word shiftWord --candidate "$out/shift.wasm"
"$lorenz" compile "$fields" "$out/flat.wasm" --word shiftWord \
  --candidate "$out/shift.wasm" --control 0 --ops 9
node tools/run.mjs "$out/flat.wasm" 71 32
```

Here `--control 0` chooses the LLVM code, which returns zero. On
`shiftWindow` the Lorenz source explicitly masks `position` with 31. LLVM
removes that mask, because a WebAssembly shift already uses the low five
bits. The [checker](../Lorenz/Wasm/Reify.lean) reconstructs this implicit mask.
The resulting four-operation module passes for `shiftWindow` and fails
for `shiftWord`. On the same inputs it would return 71.

## Evidence flow

1. Lorenz produces a [checked word module](Compiler.md#open-words-and-compiler-feedback).
   `--baseline` starts the experiment with the simple lowering.
2. Python translates those bytes to target-independent LLVM i32 IR.
   Each `local.get` reads the latest LLVM value bound to that position.
   Recycling a parameter leaves earlier LLVM values intact.
   Arithmetic wraps. Both arms of a pure conditional can run eagerly.
   To make this safe, mask every WebAssembly shift count to five bits
   and replace a zero machine divisor with one *before* the division
   or remainder. The original Lorenz guard still selects the defined answer.
   This avoids [LLVM poison from large shifts](https://llvm.org/docs/LangRef.html#shl-instruction)
   and [undefined division](https://llvm.org/docs/LangRef.html#udiv-instruction).
3. `opt` runs its O2 pipeline. `llc` produces a WebAssembly object. The
   wrapper takes the function body and adds the required explicit return.
   LLVM sometimes overwrites parameters or uses `local.tee` to save and
   reuse a value. On straight-line code the wrapper gives each write a
   fresh slot and redirects subsequent reads, preserving earlier values
   still on the operand stack. It exports only `run` and drops linker
   metadata and the unused memory import. This is an untrusted proposal.
4. `lorenz certify` decodes the proposed bytes again against the Lorenz helper.
   The [affine proof](../Lorenz/Wasm/Affine.lean) collects the difference of
   the original and reconstructed expressions using word coefficients.
   A zero difference proves equality even on overflow. The bound and
   resource checks use the certified bytes. A failed check leaves no
   output file. An existing file is never overwritten.

The wrapper has no authority to declare a function correct. Recheck the
artifact with your own Lorenz executable and source before use. LLVM versions
can generate different code. Unsupported opcodes, a different ABI or an
unproved equality can make a correct candidate inconclusive.

`python3 -B tests/llvm_word.py` additionally requires Node and
`wasm-validate`. It compares both implementations on edge cases and
seeded inputs, tests a deliberately incorrect backend, and reports
engine agreement separately for any candidate rejected by the checker.
On LLVM 21.1.8 the original checker accepted 11 of 14 outputs. Splitting
[unsigned comparisons and intervals](../Lorenz/Wasm/Algebra.lean) let it
prove the remaining three, including the two digit-sum helpers. All
8,545 engine comparisons agreed. Different optimizer versions can
produce different candidates.
