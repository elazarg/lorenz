# Does a different GPU implementation buy another resident group?

The ordinary O1/O2 search found different machine bills on 29 of 60
survey jobs. All 120 images used the same rounded allocation. An
additional LLVM instruction scheduler did change the allocation on a
separate seven-day calculation. It doubled the group count that fits
the [existing synthetic profile](../../examples/compiler/small.profile).
No kernel was dispatched.

## Replay

Use Python 3.10 or later, the Lorenz CLI and LLVM 21 with AMDGPU support,
including `opt-21`, `llc-21`, `ld.lld-21`, `llvm-readelf-21`,
`llvm-objdump-21` and `llvm-mc-21`. From the repository root, run

```sh
lake build lorenz
python3 -B experiments/review/native.py --schedule-only
python3 -B experiments/review/native.py --details
```

Use `--lorenz PATH` to compare a saved checker. With `--corpus DIR`,
the [benchmark](native.py) reuses the original survey objects from a
trusted `tests/gpu_solver.py` coverage directory. The other suites
always generate fresh objects. The script uses temporary source files
and leaves the supplied directory unchanged. One full run with fresh
objects took 47 seconds, including compiler and checker startup costs.

## How often did a job get a certified implementation?

A job fixes one helper, an array length and 128 threads per workgroup.
The survey uses O1 and O2. Each additional suite tries O1, O2 and O3
at 1,001 items. All use the ordinary Lorenz word lowering and omit
machine caps. A build yields a linked object with a readable LLVM bill.
The script then asks Lorenz to certify the native code and repeats each
successful check with the profile. A witness is a certificate that fits
the profile. Inspection alone supplies only a diagnostic bill.

Observed with LLVM 21.1.8. Distinct counts compare entire files within
each row. Every certificate in this table also passed the profile.

| Suite | Built / tried | Distinct | Certified | Jobs with a witness | Jobs without |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Original survey](../../tests/gpu_solver.py), 1,001 items | 60/60 | 43 | 60 | 30/30 | 0 |
| Original survey, 1,024 items | 60/60 | 42 | 60 | 30/30 | 0 |
| [LLVM word fixtures](../../tests/llvm_word.py) | 42/42 | 22 | 18 | 6/14 | 8 |
| Earlier exploratory expressions | 60/60 | 32 | 12 | 4/20 | 16 |
| New holdout | 24/24 | 14 | 3 | 1/8 | 7 |

* The six LLVM helpers were `lane`, `laneNumber`, `offset`, `shiftWindow`,
  `shiftWord` and `scaleEight`. The denominator includes the original
  zero-argument `literal`. The native grammar expects one or two inputs.
* The four exploratory successes were rounding up to 16, averaging
  a wrapping sum, and two expressions for the same absolute difference.
  Even equality and extracting a byte could produce unsupported code.
* The eight expressions in `HOLDOUT` were fixed before their first run
  by a reviewer who had seen the earlier results.
  Only `rowMajor`, computing `(y << 10) + x`, passed. Page count, circular
  distance, saturating subtraction, byte blending, timestamp conversion,
  cleared flags and mask dilation all missed at every level.

Each certified proposal here needs 1,024 vector and 32 scalar slots
per group. Four groups fit. The [native decoder](../../Lorenz/Gpu/Decode.lean)
rejected instruction patterns in the other proposals. A miss leaves
the implementation unproved. These small hand-selected suites give no
population success rate.

## A change that survives rounding

This example was chosen after exploring register pressure and scheduling.
It is separate from the holdout. Let bit zero record today's event and
each higher bit a day further back. Bit `i` of the result tells whether
an odd number of events occurred in the seven days preceding day `i`.
Days outside the input word contribute zero.

```v
fn priorWeek(word x) returns word steps infer {
  return (x >> 1) ^ (x >> 2) ^ (x >> 3) ^ (x >> 4) ^
         (x >> 5) ^ (x >> 6) ^ (x >> 7);
}
gpu priorWeek { items 1001; threads 128; }
```

All three ordinary optimization levels produced identical files.
The benchmark then passes the same optimized O2 bitcode to
[LLVM's experimental GCN schedulers](https://github.com/llvm/llvm-project/blob/release/21.x/llvm/lib/Target/AMDGPU/AMDGPUTargetMachine.cpp#L617-L635)
with `llc-21 -misched=...`. It also checks that explicit default
scheduling reproduces the ordinary O2 file. The extra schedules are
external proposals beyond the [solver's](../../tools/gpu.py) ordinary
optimization levels.

| Proposal | VGPRs per lane | Descriptor blocks | Vector slots per group | Groups that fit | Native check |
| --- | ---: | ---: | ---: | ---: | --- |
| O1, O2 or O3 | 10 | 2 | 2,048 | 2 | Certified |
| O2, `gcn-iterative-ilp` | 6 | 1 | 1,024 | 4 | Certified |
| O2, `gcn-iterative-minreg` | 5 | 1 | 1,024 | 4 | Inspection only |

All five proposals have 148 code bytes and 11 scalar registers per
wave. In the default schedule separate shifts use registers up through
`v9`. The six-register schedule reuses `v4` for successive shifts.
For these kernels without accumulators, the low six bits of
[`COMPUTE_PGM_RSRC1`](https://llvm.org/docs/AMDGPUUsage.html)
encode the number of [eight-register blocks](https://github.com/llvm/llvm-project/blob/release/21.x/llvm/lib/Target/AMDGPU/Utils/AMDGPUBaseInfo.cpp#L1227-L1230)
minus one. The benchmark independently reads that field from `run.kd`.
The [profile](../../examples/compiler/small.profile) has 4,096 vector
slots. Its other limits allow four groups. Dividing by 2,048 or 1,024
therefore gives two or four groups respectively.

The five-register proposal starts the output address addition before
moving its high word into a temporary. The native grammar rejects that
order. All five proposals passed [disassembly replay](../compiler/GFX90A.md)
against a separate Python oracle that counts set bits in each window.
The 5,005 active and 115 idle lanes include repeated inputs. This is
finite evidence. The allocation result concerns a model with an explicit
capacity. Actual hardware occupancy and elapsed time remain unmeasured.
