# Frozen paired supplier pilot

The [rules, tasks and scorer](README.md) were fixed at
[1e97498](https://github.com/elazarg/lorenz/tree/1e97498/experiments/review/suppliers).
All 16 entries in `TASK.sha256` matched before the first author session.
The checker, client, installer and replay dependencies are the ones in
[18d6b7d](https://github.com/elazarg/lorenz/tree/18d6b7d06dc16d6ccf9ac3a3d7333c5a59b0c001).
That commit added the check for an exactly representable **combined**
worker reservation. The pilot's guest ceiling is far below that limit.
The installer in the download and in the scoring checkout matched.

| Input | Version or SHA-256 |
| --- | --- |
| [Release workflow](https://github.com/elazarg/lorenz/actions/runs/52822938243) | `lorenz-linux-x86_64.tar.gz` |
| Embedded commit | `18d6b7d06dc16d6ccf9ac3a3d7333c5a59b0c001` |
| Archive | `4e24d2361089b7a3e73f9363127920075d5b1f4ec200d1da4c5cccf3ed049723` |
| Checker executable | `6216e2d932ae39a5db60431c9e3ed6ad4c1824bb571665f1d15be8e8b15f6dc3` |
| `../batch/budget.mjs` | `98edc1d7cb4328a57ad168bbb954004d2c282ee01289b1c065d4019530c080f6` |
| Lean | 4.37.1 |
| Clang and LLD | 21.1.8 |
| Node.js | 22.22.1 |
| WABT | 1.0.36 |

Each new AI author session gets a separate [kit](kit.py) from this
extraction and a fifteen-minute limit. The coordinator assigns a seat,
collects final files and checks eligibility. No scoring feedback goes
to authors. Isolation is by instruction. The coordinator can see the
programs during manual screening. Neither human authoring nor human
review costs are measured by this setup.

The nightly tag moves. For a later reconstruction use the recorded
commit with `lake build lorenz` and `bash tools/bundle.sh
lorenz-linux-x86_64.tar.gz`. A rebuild may differ at the byte level.
Record that distinction when comparing results.
