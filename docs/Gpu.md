# A GPU resource contract

A `gpu` declaration applies one visible word helper to independent array
elements. Each active work-item takes the word at the same index in each
input array and writes its result to a disjoint output array. The source
sets the limits. The GPU compiler must find an implementation whose
instructions and resource declarations pass Lorenz's checks.

Here is a small standalone library.

```v
fn triplePlus(word x) returns word steps infer {
  return x * 3 + 7;
}

gpu triplePlus {
  items 1001;
  threads 128;
  read_bytes <= 4004;
  write_bytes <= 4004;
  lorenz_steps <= 6006;
  vgprs <= 4;
  sgprs <= 11;
  code_bytes <= 104;
}
```

There are eight workgroups. Only 105 threads in the last group have
an element to process. The other 23 must leave the arrays alone. The
source price is six Lorenz steps per active invocation. The register budget
applies to the compiled GPU code, so checking the source leaves it open.

## Compile and recheck

The [example library](../examples/compiler/maps.lorlib) computes the group
width with [`comptime`](Comptime.md) and also forbids spills, fixed shared
allocation and fixed private storage for `triplePlus`.

Run from the repository root after `lake build`. The solver uses LLVM 21
with the AMDGPU target, `opt-21`, `llc-21`, `ld.lld-21` and
`llvm-readelf-21`. The Lorenz commands alone can inspect a request or recheck
an existing image. These commands operate offline.

```sh
lorenz=.lake/build/bin/lorenz
src=examples/compiler/maps.lorlib
profile=examples/compiler/small.profile
out=$(mktemp -d)
"$lorenz" comptime "$src"
"$lorenz" gpu "$src" triplePlus
python3 -B tools/gpu.py "$src" triplePlus "$out/triple.hsaco"
"$lorenz" gpu "$src" triplePlus --certify "$out/triple.hsaco"
python3 -B tools/gpu.py "$src" shiftWord "$out/shift.hsaco" --min sgprs
python3 -B tools/gpu.py "$src" lane "$out/lane.hsaco" --profile "$profile"
"$lorenz" gpu "$src" lane --certify "$out/lane.hsaco" --profile "$profile"
```

The [solver](../tools/gpu.py) starts with a checked Lorenz word module.
[LLVM](AMDGPU.md) proposes GPU objects at O1, O2 and O3 by default.
Use `--mode O1 --mode O2` to try just those two. O0 is also available.
With `--schedules`, each selected level above O0 also tries LLVM's
[iterative ILP and minimum-register schedulers](https://github.com/llvm/llvm-project/blob/release/21.x/llvm/lib/Target/AMDGPU/AMDGPUTargetMachine.cpp#L617-L635).
These experimental schedules add two proposals per level. The ordinary
search does no extra builds.

Lorenz certifies each candidate against the requested function, all source
limits and the optional allocation profile. Only successful candidates
enter the ranking. `--min` chooses one machine cost, defaulting to
`code_bytes`. With a profile, `--max resident_groups` chooses the largest
certified group count after rounding. Ties use the machine costs in the
order shown by `--help` and then proposal order. For a residency ranking,
the solver rechecks every competing certificate. It always rechecks the
winner immediately before publishing and refuses to overwrite an existing
path.

A miss only rules out the candidates that failed their checks. An
unsupported instruction sequence can make validation inconclusive even
when the machine code would work. The tool never substitutes a metadata
check for an instruction check.

## How the limits change the winner

These are observed LLVM 21.1.8 results on the example. They can change
with the backend. Generate the proposals and recheck their bills on
each deployment.

| Helper | O1 | O2 | Constraint |
| --- | --- | --- | --- |
| `triplePlus` | 5 vector registers, 104 bytes | 4 vector registers, 104 bytes | `vgprs <= 4` selects O2 |
| `shiftWord` | 11 scalar registers, 140 bytes | 12 scalar registers, 136 bytes | `sgprs <= 11` selects O1 |

For the two-input `shiftWord` map, raising the cap to 12 allows a choice
between `--min sgprs` and `--min code_bytes`. The
[regression test](../tests/gpu_solver.py) makes this change in a
temporary copy, checks both images, and also tests a changed source
between proposal and publication.

```sh
python3 -B tests/gpu_solver.py
```

Add `--coverage` to generate 30 small arithmetic functions on both a
partial and an exact workgroup boundary. The test reports which of O1
and O2 can be certified for each function and grid. The initial run
accepted 43 of 60 objects at 1,001 items and 50 of 60 at 1,024 items.
At each size, 25 of the 30 functions had a certified implementation.
After adding overlapping address calculations, partial waits, fused
shifts and unsigned comparisons, all 120 objects passed on LLVM 21.1.8.
The coverage test requires all 120 builds and native certificates on
that toolchain. On other versions it reports coverage for comparison.
The partial wait makes only the first of two ordered global reads
available. The checker rejects reading or overwriting the second
destination until the full wait, including an implicit high word write.
See [the instruction tests](../tests/GpuNative.lean) and the
[MI200 ISA, pp. 30–31](https://www.amd.com/content/dam/amd/en/documents/instinct-tech-docs/instruction-set-architectures/instinct-mi200-cdna2-instruction-set-architecture.pdf).
An unsigned equality or inequality comparison can supply a Boolean
mask or the carry bit for a conditional increment. The checker requires
the consumer to follow the comparison immediately. The [page-count
experiment](../experiments/review/NATIVE.md#consuming-a-comparison-bit)
tests both consumers with mixed lanes, including carry overflow.
A change in instruction scheduling alone can affect coverage.
[Independent replay](../experiments/compiler/GFX90A.md) exercises the
actual registers, addresses and control masks using LLVM's disassembly.

## Units and lifetime

Place the declaration after the helpers and before procedures or the
pool. `items` and `threads` are required. Other fields are optional and
each field occurs at most once.

| Source field | Meaning |
| --- | --- |
| `items` | Active indices on the one-dimensional grid |
| `threads` | Work-items per workgroup, from 1 through 1,024 |
| `read_bytes <= N` | Logical input size, four bytes per argument per item |
| `write_bytes <= N` | Logical output size, four bytes per item |
| `lorenz_steps <= N` | Sum of the Lorenz helper's published step ceilings |
| `vgprs <= N` | Vector registers per work-item |
| `sgprs <= N` | Scalar registers per wave |
| `group_bytes <= N` | Fixed shared bytes per workgroup |
| `private_bytes <= N` | Fixed private bytes per work-item |
| `vgpr_spills <= N` and `sgpr_spills <= N` | Reported vector and scalar spill counts |
| `code_bytes <= N` | Bytes in the kernel's machine instruction symbol |
| `resident_groups >= N` | Required simultaneous groups under the supplied profile |

The seven machine upper bounds are also the available `--min` goals.
Logical payload bounds say nothing about cache traffic. The unrounded
register counts and fixed storage declarations are interpreted according
to the [AMDGPU ABI](https://llvm.org/docs/AMDGPUUsage.html). For
explicitly metered transfers or launches in a host pool, use distinct
[named quotas](Quotas.md).

## Allocation profile

The caller supplies [a profile](../examples/compiler/small.profile)
independently of the Lorenz source. Its capacities and allocation granularities
are assumptions for one abstract resource pool. With a profile, at least
one group must fit. A source clause `resident_groups >= N` requires a
profile and raises the minimum to `N`.

In the example, a 128-thread workgroup uses two 64-lane waves. The
profile rounds four vector registers to eight per lane and eleven scalar
registers to sixteen per wave. Each workgroup therefore needs 1,024
vector slots and 32 scalar slots. With 4,096 vector slots, four groups
can fit simultaneously. Reducing the capacity to 4,095 leaves room for
only three groups and rejects `lane`. The [resource model](../Lorenz/Gpu/Model.lean)
proves this maximum for the given profile. The profile makes no
prediction about hardware scheduling or execution time.

## Finding a schedule that fits

In [prior-week.lorlib](../examples/compiler/prior-week.lorlib) a word
records one event flag per day. Each output bit indicates whether an
odd number of events occurred in the preceding seven days. Days before
the start of the record count as zero. This map requires four simultaneous
groups under the same `small.profile`.

```sh
week=examples/compiler/prior-week.lorlib
profile=examples/compiler/small.profile
week_out=$(mktemp -d)
# On LLVM 21.1.8 the ordinary search fails and leaves no output.
python3 -B tools/gpu.py "$week" priorWeek "$week_out/ordinary.hsaco" --profile "$profile"
python3 -B tools/gpu.py "$week" priorWeek "$week_out/week.hsaco" \
  --profile "$profile" --mode O2 --schedules --max resident_groups
.lake/build/bin/lorenz gpu "$week" priorWeek --certify "$week_out/week.hsaco" --profile "$profile"
```

On LLVM 21.1.8 all three ordinary levels used ten vector registers per
lane. The profile rounds ten to sixteen, so each group uses 2,048 slots
and only two fit. The iterative ILP schedule uses six registers, rounded
to eight. Its 1,024 slots per group allow four groups to fit. Both
versions have 148 code bytes and eleven scalar registers per wave.

The minimum-register schedule reports five vector registers. Its
address calculation falls outside the native instruction grammar.
Even `--min vgprs` must skip it. The [separate replay](../experiments/review/NATIVE.md)
checks all five schedules, reads the register blocks from the linked
files and tests the results on sample data. The group counts describe
the supplied model. No device throughput has been measured.

## What the checks establish

`lorenz gpu FILE FN` checks the request, including the rounded 32-bit grid,
logical payload and Lorenz work. `--inspect` decodes the linked object and
checks its ABI, resource declarations and allocation constraints.
Different computations can have identical requirements. For example,
these commands use `lane` as a proposed implementation of `triplePlus`.

```sh
"$lorenz" gpu "$src" triplePlus --inspect "$out/lane.hsaco"
"$lorenz" gpu "$src" triplePlus --certify "$out/lane.hsaco"
```

The first command can accept the declarations. The second must fail
because the two functions disagree. `--certify` additionally checks the
recognized instruction sequence against the Lorenz helper using the
[integer lane model](../Lorenz/Gpu/Instruction.lean).
[`Certificate.step`](../Lorenz/Gpu/Validate.lean) relates each lane to the
source for arbitrary input words. `address_ok` justifies its active
array accesses, and `full_trace` accounts for the logical bytes in
any permutation of the grid.
[`Certificate.end_to_end`](../Lorenz/Gpu/Certified.lean) starts from the
submitted file. It proves each output slot is written once and bounds
the sum of the actual source charges for those writes. It also checks
the machine resource limits and, when provided, the allocation profile.

[`GpuProof.launch`](../tests/GpuProof.lean) checks a particular source
text and the 104 bytes of `triplePlus` in Lean's kernel. For any matching
inspected image it proves 4,004 bytes read, 4,004 written, at most 6,006
source steps and 23 idle lanes. Each store computes `x * 3 + 7` modulo 2³².
The proof keeps the linked wrapper as a premise. The executable checks
that wrapper for the supplied file.

To discharge the wrapper premise in Lean too, run

```sh
python3 -B tests/gpu_solver.py --kernel
```

[`GpuProof.concrete`](../tests/GpuImage.lean) embeds all the bytes
of the selected file and proves that the production ELF reader and
resource checks accept it. The observed LLVM 21.1.8 file had 4,376 bytes.
The proof uses an equivalent packed representation to avoid repeatedly
traversing array prefixes during kernel reduction. The test requires the
104-byte instruction body in the example. A different valid compiler
output can pass `--certify` while failing this specific regression test.

Add `--suggest` after `--certify IMAGE` to recover a candidate source
formula from a successful native check. This option uses the same
[public proof](LLVM.md#recovering-a-source-promise) as WebAssembly.
Inspection alone cannot produce a formula.

Coverage is limited to a subset of `gfx90a` code objects and integer
instructions. For example, the compiler can generate a `quotient`
kernel using instructions the native checker cannot yet validate. The
[launch model](../Lorenz/Gpu/Launch.lean) uses the requested grid and valid,
aligned buffers. The host must supply the correct device, ABI, byte
image, launch dimensions and disjoint arrays. The correspondence between
the modeled instructions and physical hardware remains an assumption.
No command here dispatches device work.
