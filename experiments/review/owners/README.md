# Return a live owner on fresh input

The [driver](Run.lean) stages a dense array, calls an exported procedure
and returns the resulting owner. From the repository root, run

```sh
lake build lorenz
d=experiments/review/owners
lake env lean --run "$d/Run.lean" "$d/cases.lorlib" frame 42,0,7 93 10 2
python3 -B "$d/check.py"
```

After the command and library, supply the procedure, a list of words
(`-` for empty), steps, **total** cells, frames and any scalar arguments.
With just the library, send one request per line. Each request starts
with a new dense buffer. The driver accepts one returned array or a
choice of two arrays. It uses the same type-directed calls and gate
checker as a pool. The model excludes host I/O.

[Staging](../../../Lorenz/Owner.lean) costs `n+3` steps,
`n+1` cells and no frames. The call sees the remaining grant.
`total` gives the three peaks including staging. `work` gives the step
debit. `live` counts the owner and **all** capacity owned at return.
The caller must account for this storage after the call. `next` is the
first cell count that could change the reservation history for these
same inputs. A dash means all larger grants give the same result.
A checker limit is inconclusive even if there is ample source funding.

## A one-cell hole

The [small framer](cases.lorlib) tries to reserve a wire while a word
stores the count. If this fails it releases the word before retrying.
For `[42,0,7]` the wire is `[42,0,0,7,0,1]`. Allow two frames.

| Steps | Total cells | Result | Step peak | Step debit | Cells live | Refusals |
| ---: | ---: | --- | ---: | ---: | ---: | ---: |
| 93 | 6–10 | Right, original | 93 | 88 | 4 | 2 |
| 93 | 11 | Denied | 130 needed | — | — | — |
| 130 | 11 | Left, wire | 130 | 130 | 7 | 1 |
| 93 | 12 or more | Left, wire | 93 | 93 | 7 | 0 |

At 11 cells the retry can pay for the wire. It also has to run the
encoder again. At 12 cells the first attempt succeeds. With five or
fewer cells the initial owners and saved count cannot all coexist.

## Other observations

- `insort_right` on `[1,6]` with `4` returns the original at six cells.
  At seven cells it returns `[1,4,6]` with capacity four.
- `appendPair` on `[1]` with `8,9` can return right with `[1,8]`.
  The first append has already committed.
- `preallocate` can cancel a write and keep a larger allocation while
  preserving the input contents.

The [independent model](check.py) checks tags, capacity, contents,
staging, call and total charges, refusal counts and the next threshold.
It also probes insufficient grants, scalar arity, private names and the
evaluation limit. The driver is an experiment. Its working input must
fit the CLI array limit, and each new request starts without spare cells.
