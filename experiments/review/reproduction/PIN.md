# Frozen author pilot release

The published Linux x86-64 archive passed its bundled checks. The trial
uses four separate extractions of this download. The [tasks and scorer](README.md)
are fixed at [79a0316](https://github.com/elazarg/lorenz/tree/79a0316/experiments/review/reproduction).
All three entries of `TASK.sha256` matched before opening the sessions.

| Item | Value |
| --- | --- |
| [Release workflow](https://github.com/elazarg/lorenz/actions/runs/52797908966) | `lorenz-linux-x86_64.tar.gz` |
| Embedded commit | [404c9f83d07495d999db17f1bded627539b3b777](https://github.com/elazarg/lorenz/tree/404c9f83d07495d999db17f1bded627539b3b777) |
| Archive SHA-256 | `e837dd6528658ff334971bd2d864ba7aa7f510997c3f2af787b728d5faa818ea` |
| Node.js | 22.22.1 |

The nightly tag moves. To reproduce the test if the archive has been
replaced, check out the recorded commit, run `lake build lorenz` and
`bash tools/bundle.sh lorenz-linux-x86_64.tar.gz`. A rebuild need not
match the archive hash. Report the rebuild separately.
