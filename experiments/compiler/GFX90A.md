# Replaying the emitted GPU instructions

Does the image that LLVM actually linked perform the same operation
as the [Lorenz map](../../docs/Gpu.md)? The source checker, native
validator and host replay could agree while missing an error in register
allocation, lane masking or address construction. This experiment takes
a separate route through the linked object.

```sh
lake build
lake env lean --run tests/GpuNative.lean
python3 -B experiments/compiler/gfx90a.py
```

Run from the repository root with LLVM 21, including the AMDGPU target,
LLD, `llvm-objdump-21` and `llvm-mc-21`. The script runs the
[coverage generator](../../tests/gpu_solver.py), then replays every
proposal regardless of its proof status. For a trusted local directory
containing the generator's `survey.lorlib` and objects, use `--corpus DIR`
to bypass generation. That path needs only Python and the disassembler
and assembler. No GPU is required.

## Method

The [simulator](gfx90a.py) reads instruction text and program counters
from LLVM's disassembly. It uses no Lorenz instruction decoder, formula
rewriter or expected results from the checker. It follows the
[MI200 instruction set](https://www.amd.com/content/dam/amd/en/documents/instinct-tech-docs/instruction-set-architectures/instinct-mi200-cdna2-instruction-set-architecture.pdf)
for the instructions used here.

* Before simulation, `llvm-mc-21` reassembles the entire disassembly
  through `s_endpgm` for `gfx90a`. The encoding of each instruction must
  match the words printed by `llvm-objdump-21`. This also detects operands
  that the disassembler rounds to a legal register number.
* Each wave starts with 64 active lanes, one shared scalar register
  file and a separate vector register file per lane. Comparisons,
  conditional masks and additions with carry use the individual bits of
  the wave's condition mask. A branch on empty EXEC uses a byte address
  calculated from its signed word displacement.
* Kernel arguments hold full 64-bit pointers. Three different low-word
  boundaries force carries at different indices in the two inputs and
  the output. Vector loads can remain pending through a partial wait.
  Reading or overwriting any pending destination word fails the experiment.
  Pair writes reserve both words even if a later operation uses just one.
* Each function sees the same inputs. The first 400 pairs cover a
  product of twenty edge values including zero, 31, 32, 33, the
  boundaries around 64, 512 and 4,096, and the largest word. Seeded
  unsigned words fill the remaining positions.
  Independent Python functions supply the expected output words.
  Every lane must read the right addresses and write exactly once
  to its assigned address, or perform no array accesses if inactive.

## Results

The LLVM 21.1.8 run covered 30 helpers, O1 and O2, and 1,001 and 1,024
items per map. All **120 linked images** (85 distinct files by content)
round-tripped and matched the expected trace for
1,920 waves, 121,500 active lanes and 1,380 idle lanes. These totals
count repeated inputs across implementations.

The assembler supplied same-size replacements in copies of the linked
images. Changing an addend from seven to eight kept every address valid
and produced the wrong word at index zero. Admitting a shift by 32
first failed at index 26 in the expanded edge set. Extending the tail by one caused an invalid
read. Relaxing a load wait exposed an unavailable register.

For `(x * 3 + 7) ^ (y & 31)`, the O2 code waits for the first input
and computes the product while the other load can still be pending.
Moving the result to the legal pair `v[4:5]` also writes its high word
to `v5`, the second load's destination. The first simulator allowed that
write. A late load then hid the mistake. With both loads complete at
the first wait the same bytes gave 7 instead of 6 at index one. The
[native checker](../../tests/GpuNative.lean) already rejected the overlap.
The simulator now rejects it too and replays this control under both
completion orders. The unchanged image passes both schedules. These
extra runs are separate from the survey totals.

Two more controls change raw register fields. The
[MI200 ISA §§3.6.3–3.6.4](https://www.amd.com/content/dam/amd/en/documents/instinct-tech-docs/instruction-set-architectures/instinct-mi200-cdna2-instruction-set-architecture.pdf#page=24)
requires even register pairs for 64-bit operands. Moving the multiply-add
result to `v[3:4]` and the store source to `v3` preserved the simulated
answer in an earlier replay. LLVM rejects that pair on assembly. For the
odd saved EXEC pair `s[1:2]`, LLVM prints `s[0:1]` with a warning and the
bytes change on reassembly. The [native tests](../../tests/GpuNative.lean)
also check the last legal pair `v[254:255]` and reject an out-of-range pair.

[LLVM records VCC use](https://github.com/llvm/llvm-project/blob/release/21.x/llvm/lib/Target/AMDGPU/AMDGPUResourceUsageAnalysis.cpp#L207-L215)
in its register analysis. Inspection reads the `run.uses_vcc` symbol.
Certification requires it to be one because every supported address
calculation uses VCC to propagate a carry between the low and high words.

Neither survey size has an entirely inactive wave. Changing both the
tail test and logical length to 935 supplied one. The correct branch
skipped to termination. Moving its target back one instruction word
landed inside the preceding store and the simulator rejected it.

This is a finite comparison under a fixed ABI and launch shape. LLVM's
assembler and disassembler can share errors. Reassembly can also reject
a valid alternative encoding. The replay uses a conservative delayed-load
schedule and models only these integer and memory instructions. It
does not test hardware execution, cache behavior, timing, occupancy or
arbitrary binaries. Simulation cannot substitute for `lorenz gpu --certify`.
