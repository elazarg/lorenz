# Repeating the outside-function trial

The [design](DESIGN.md) is `945deee`. The [development decision](DEVELOPMENT.md)
and checker are `228727f`. The inputs, order, wrappers and scorer in
this directory are fixed before scoring. No supplier code is embedded.
[Source pins](sources.json) include the exact files and checksums.
Use this directory from the recorded trial revision with Python 3.10+,
Z3 4.13.3.0, the pinned Lean toolchain, Clang and LLD 21.1.8, Node
22.22.1 and WABT 1.0.36.

The build uses the packaged wasm32-wasi sysroot and compiler runtime.
For example, where the packages below are available, these commands
extract local copies. Run from the repository root.

```sh
work=$(mktemp -d)
(
  cd "$work"
  apt-get download wasi-libc=0.0~git20250726.3f7eb4c-4 libclang-rt-21-dev-wasm32=1:21.1.8-6ubuntu1
  for deb in *.deb; do dpkg-deb -x "$deb" sysroot; done
)
root="$work/sysroot/usr"
rt="$root/lib/llvm-21/lib/clang/21/lib/wasi/libclang_rt.builtins-wasm32.a"
t=experiments/review/outside
python3 -B "$t/build.py" "$root" "$rt" "$work/src" "$work/dev" --download --development
node "$t/queue.mjs" --control
python3 -B "$t/prove.py" "$work/dev"
python3 -B "$t/build.py" "$root" "$rt" "$work/src" "$work/images"
python3 -B "$t/prove.py" "$work/dev" "$work/images" > "$work/proofs.jsonl"
node "$t/queue.mjs" "$work/images" "$work/proofs.jsonl" > "$work/queue.json"
```

The [builder](build.py) checks the source hashes, libc archive, reactor
startup and compiler runtime, then validates each build. The
[controls](prove.py) require 126,990 on the original frame module and
73,738 on the decimal-prefix development guest. The [diverging
control](refuse.wat) must fail certification and exhaust runtime fuel
at length seven.

[The workload](cases.mjs) uses seven lengths from 64 through 4,096
bytes. For every function and length use variants 0 and 1 for
calibration. Shuffle variants 2–5 together by a fixed permutation
with seed 173. The results include header and JSON token counts,
text lengths and validity, checksum values, search positions, and LZ4
blocks checked by decompression. The same function and length can have
different costs.

[The meter](meter.mjs) checks the list of charged operators against
WABT disassembly. Charge one per original operation including block
entry, branches and calls. Delimiters `else` and `end` are free, as is
falling off the end of a function. Instrumentation overhead, module
instantiation, initialization, copying, and publication are outside
the trial balance. Each request uses a fresh instance and there are
no host imports.

[The scorer](queue.mjs) checks each calibration and test call on the
original binary and a metered copy. It retries at the observed charge,
then at one less to check for a cutoff. These observations are for
verification. The queue receives only the estimated charge, proved
quote if available, the inputs and an oracle to check its outputs.
It debits actual executions again under each admission policy.
The optional subset uses the same relative order and only the
calibration balance of certified functions.
