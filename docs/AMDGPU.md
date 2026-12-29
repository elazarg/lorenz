# Measuring a compiled GPU map

A budget of four vector registers per work-item can distinguish two
implementations with the same source, launch shape and code size. With
LLVM 21.1.8 targeting `gfx90a`, one implementation of `x * 3 + 7` used a
fifth register for the high half of an address. Another reused a register
that was no longer live. Both produced 104 bytes of kernel instructions.

## Replay without a GPU

Run from the repository root after `lake build`. This experiment uses
`opt-21`, `llc-21` with AMDGPU support, `ld.lld-21`, `llvm-readelf-21`
and `clang-21`. The [test](../tests/amdgpu_backend.py) builds real AMDHSA
code objects and checks the map body on the host.

```sh
python3 -B tests/amdgpu_backend.py
```

To compare the register requirements of the same checked Lorenz helper with
two optimization levels, run

```sh
python3 -B - <<'PY'
from pathlib import Path
from tempfile import TemporaryDirectory
from tools import amdgpu, llvm_word

word = llvm_word.lower_word("examples/compiler/fields.lorlib", "shiftWord")
with TemporaryDirectory() as directory:
    for mode in ["O1", "O2"]:
        output = Path(directory) / (mode + ".hsaco")
        print(mode, amdgpu.build(word.wasm, 1001, 128, output, mode=mode))
PY
```

The input here is the [verified WebAssembly](Compiler.md) word
implementation. [The backend](../tools/amdgpu.py) maps its
[LLVM function](../tools/llvm_word.py) over arrays. The toolchain inlines
the function, optimizes and lowers the kernel to machine instructions,
and links an AMDHSA code object. `report` reads the dynamic symbol table
and AMDGPU metadata from the linked file using `llvm-readelf-21`.
Use this diagnostic reader only on local compiler outputs. It gives no
proof of equivalence to the original Lorenz function.

## What changed

All rows use 1,001 items and 128 threads per workgroup. Each row compares
two proposals for the same Lorenz operation.

| Lorenz helper | First proposal | Second proposal | What the limits distinguish |
| --- | --- | --- | --- |
| `triplePlus` in the test | O1, 5 VGPR, 104 bytes | O2, 4 VGPR, 104 bytes | Only O2 fits 4 VGPR |
| [`shiftWord`](../examples/compiler/fields.lorlib) | O1, 11 SGPR, 140 bytes | O2, 12 SGPR, 136 bytes | An 11 SGPR cap favors O1. A 136 byte cap favors O2. |
| [`pairScore`](../examples/words.lor) at O2 | Baseline Wasm, 24 VGPR, 22 SGPR | Default Wasm, 32 VGPR, 16 SGPR | A target with a tight vector register budget can favor the larger Wasm lowering. |

These choices are observations for this toolchain. A different code
generator may make different choices. The same Lorenz price applies to both
proposals in each row. On `pairScore`, optimizing the first target alone
would discard an interesting GPU candidate before the register allocator
even runs.

## Launch obligations

The `run` kernel takes one global array pointer per input, in Lorenz parameter
order, then the output pointer. All arrays must be disjoint, aligned to
four bytes and valid for at least `items` words. The host must satisfy the
code object's remaining ABI requirements, including any implicit
arguments. There is one logical mapping per valid index. The wrapper
itself has no shared scratch space or inter-thread communication.

Use one dimension with `threads` work-items per workgroup and
`ceil(items / threads)` complete workgroups. In the last workgroup, a
conditional suppresses both reads and writes past the logical extent.
The backend rejects rounded launches exceeding the 32-bit
[HSA grid size](https://raw.githubusercontent.com/ROCm/ROCR-Runtime/amd-staging/runtime/hsa-runtime/inc/hsa.h).
Thus every linear index fits in an unsigned word. Zero-extension to 64
bits precedes scaling the word index by four. A physical device or
driver may impose further limits.

## Reading the bill

The [AMDGPU ABI](https://llvm.org/docs/AMDGPUUsage.html) gives the
resource declarations their scopes. Scalar registers are counted per
wavefront. Vector and accumulator registers are counted per work-item.
Fixed group storage is in bytes per workgroup. Fixed private storage is
in bytes per work-item. The kernel argument segment has its own size.
Spill counts describe stores introduced by register allocation. Code
bytes come from the `run` symbol so section padding is excluded.

The raw register counts precede allocation rounding. Zero fixed private
storage can coincide with spills. For example, the O0 `lane` kernel with
a partially used final workgroup reported six scalar and two vector
spills, two accumulator registers and zero fixed private bytes. A shader
occupancy or elapsed-time claim would require further evidence.

For the execution check, the test replaces the two work-item and
workgroup ID intrinsics with arguments, converts global pointers to host
pointers, and compiles the remaining LLVM body for the host. It shuffles
the dispatch order and checks the input arrays, output values and
untouched padding against independent arithmetic. The experiment also
compiles a near-limit grid without allocating its arrays. No device
execution is assumed.
