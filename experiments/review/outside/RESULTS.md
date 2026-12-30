# No certified entries on ten outside functions

**Stop work on a general Wasm admission tool.** All ten selected
functions built, validated and ran. The reader refused eight, so at
most two could have passed. The search proved neither at 4,096 bytes.
This misses the [minimum of six](DESIGN.md#decision) on coverage alone.

## Where the checker stopped

We used six existing projects, a single compiler configuration and
[small adapters](adapter.c). Two separate checks matter. The Lean reader
has to accept the entry. The search has to find a decreasing balance
that Lean can verify. We ran the search on all ten entries, including
ones the reader had refused. The two can reject for different reasons.

| Entry | Lean reader | First obstacle reported by search |
| --- | --- | --- |
| zlib `adler32_z`, `crc32_z` | Accepted both | No decreasing counter found |
| utf8.h `utf8nlen` | Refused | No decreasing counter found |
| utf8.h `utf8nvalid`, PicoHTTPParser request, jsmn parser | Refused | `br_table` |
| PicoHTTPParser response, libc `memchr` and `strnlen` | Refused | Internal call |
| LZ4 block compression | Refused | `0xfc` prefixed operation (`memory.fill`) |

[Per-entry results](proofs.jsonl) include hashes, byte sizes, reader
diagnostics and search results. All ten binaries were distinct. None
qualified for the second pass at smaller lengths. A refusal says that this checker
could not establish the bound. It says nothing about whether the
operation is bounded. Adding one missing instruction would give no
assurance of success on the rest of that function.

The [earlier compiler setup](../suppliers/c.mjs) disabled loop
unrolling and jump tables and used no standard library. This
[build](build.py) allowed all three. Both the programs and the
compilation conditions changed. None of these ten functions was
written in Lorenz. The trial tests coverage of the frozen tool under
these conditions. It provides no direct comparison of languages.

## What ran on one balance

The 140 calibration calls cost **3,104,770** guest instructions. We
gave each policy that balance for the same 280 test calls. Completing
all of them without a cap took 6,575,869. Only normal returns were
published. Each call had fresh private state and no imports.

| Policy | Completed | Skipped | Cut off | Work on completed calls | Discarded | Idle |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Require proof | 0 | 280 | 0 | 0 | 0 | 3,104,770 |
| Use remaining fuel | 128 | 151 | 1 | 2,998,735 | 106,035 | 0 |
| Measured maximum plus 25% | 132 | 120 | 28 | 2,769,567 | 334,924 | 279 |

The estimate returned four more results than plain fuel in this order
and discarded over three times as much work. These are counts of
different calls, with no weights for their value. The
[queue record](queue.json) reports no common certified subset.
**The fuel stopping condition followed automatically.** With no
certificates, the proof policy completes zero calls and leaves the
entire balance idle. Any fuel policy within budget must complete at
least zero calls and cannot discard more than that balance. This adds
no independent evidence against proofs. The trial cannot tell us how
tight a successful proof would have been or compare throughput on
certified code.

## Checks and limits

The [design](DESIGN.md) was fixed at `945deee`, the
[one development round](DEVELOPMENT.md) at `228727f` and the
[workload and scorer](RUN.md) at `7ccf6e1`. The positive controls
reproduced 126,990 and 73,738. The guest looping forever at length
seven was refused and exhausted its 5,000 fuel at runtime. All 420
calibration and test calls passed the reference checks, matched the
unmodified guest at their exact measured charge and cut off at one
less. A second build and run reproduced all ten binaries and both
result files byte for byte. To repeat, follow [RUN.md](RUN.md) and
compare the outputs with `proofs.jsonl` and `queue.json` here.

This is a convenience sample of library functions with generated
inputs. The meter omits initialization, instrumentation overhead,
copying, publication and host work. A cutoff wastes work but need
never publish an incomplete result in this host. A host that must
commit during execution faces a different decision.

Keep the [proofs for the previous ten binaries](../../compiler/ceilings/README.md).
They were developed with those binaries in hand. Reopen deployment
work only with a specific host whose meter and effect rules make an
advance guarantee change a real decision.
