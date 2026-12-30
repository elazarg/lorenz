# Does refusal change useful work outside the language?

A single worst case can tell a host how much to reserve for any scratch
size. It cannot tell the host which scratch sizes let the same task fit
a smaller move allowance. Test the practical difference on one existing
adaptive implementation before proposing a new language feature.

## Choice and units

Use the unmodified [libstdc++ 15.2 stable partition](https://gcc.gnu.org/onlinedocs/gcc-15.2.0/libstdc%2B%2B/api/a00737_source.html#l01452)
over an array of move-only records. Keep the original order within both
groups. We have read the algorithm and its [buffer retry policy](https://github.com/gcc-mirror/gcc/blob/releases/gcc-15.2.0/libstdc%2B%2B-v3/include/bits/stl_tempbuf.h#L143-L157).
They make this a deliberately favorable test for a profile. We have
tried the Lorenz reservation and quota syntax on made-up prices.

Count moves, including move construction, assignment and buffer setup.
Count temporary capacity in records, with the input held separately.
Instrument the record type and the exposed nonthrowing allocation
function. Cap the allocation and let the library choose each retry.
Check that each element is tested once. Exclude allocator work,
predicate time, recursion stack and the caller's storage. An allowance
in moves cannot be interpreted as a wall-clock deadline.

## Predictions before execution

From the input readiness bits alone, predict the requested buffer sizes
and move costs. Build a closed Lorenz client that tries the predicted
sizes in order and spends the corresponding `Moves` quota. Its price
schedule must come from `lorenz explore` before running the C++ guest.
Do not feed native observations into the client. Two pool cells hold
the array header and purse. Release the scratch before settling the
move debit. Keep the pool's own step price separate.

The client is a model of the resource decisions. The link to native
C++ is tested, including the stable output, with no proof of the C++
standard library or of the prediction code. Report how much comes
from the independent cost model and what the language adds.

## Cases and decision

1. Exhaust every bit string of length zero through nine. Also test
   lengths 16, 31, 32, 127, 128, 255, 256, 1,024 and 4,096 with six
   patterns each. Use all false, all true, alternating from false,
   alternating from true, the first half false then true, and a
   periodic readiness test `i % 7 < 3` starting at index zero.
2. At every scratch cap from zero through one past the input length,
   compare the predicted allocation attempts, selected capacity,
   charged moves, partition point and stable permutation to the native
   execution. Record any disagreement. A mismatch blocks a claim of
   agreement until explained, including what changed in a rerun.
3. Seek a **strict interior peak**, more moves at some intermediate
   capacity than at both zero and full capacity for the same data.
   This would make a test of the two extremes unsafe. Report the
   shortest example and a mixed large one if available. Check the
   result again after subtracting modeled buffer setup to isolate
   algorithmic work.
4. If there is no such example, stop using this algorithm as evidence
   for a disconnected set of affordable capacities. If one exists,
   show a concrete move budget, allowed ranges and the answer from a
   simpler host that always caps scratch at one chosen size. A positive
   result establishes a phenomenon in one implementation. It cannot
   establish demand for a new language or a rule for other libraries.
