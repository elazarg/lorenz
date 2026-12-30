# When extra memory costs more moves

A batch holds 4,096 records. The first 2,048 are waiting. The rest
are ready. Put the ready records first while preserving the original
order within each group. Give the caller a **10,500-move allowance**.
An unchanged `std::stable_partition` in libstdc++ 15.2 did this.

| Scratch slots available | Slots obtained | Moves | Fits? |
| ---: | ---: | ---: | --- |
| 0 | 0 | 6,144 | Yes |
| 511 | 256 | 10,497 | Yes |
| 512 | 512 | 10,753 | No |
| 2,048 | 2,048 | 12,289 | No |
| 4,096 | 4,096 | 10,241 | Yes |

The affordable ranges are **0–511 and 4,096 up** in the model.
Both extremes passed. Charging the peak at every size would reject
every call. A caller who can force the in-place algorithm can also
just offer zero for this input. That is a good control. On an alternating
batch starting with a waiting record, zero costs 39,936 moves and
4,096 slots cost 10,241.

The peak persists if we exclude buffer setup. The two extremes then
cost 6,144 moves each, while 2,048 slots cost 10,240. With a half
buffer, the library moves a whole half of waiting records through the
buffer before rotating the halves. This extra work buys no change to
the result.

## What we compared

We [specified the test and decision](DESIGN.md) after reading the
implementation, before native execution. We used 1 for ready and 0
for waiting. All 1,023 bit strings of lengths zero through nine and
54 larger patterned inputs were included. No production traffic or
outside operator participated.

1. After reading the algorithm we [translated its move counts into
   Python](replay.py). The model skips the ready prefix and predicts the
   scratch requests, halving and rounding up on refusal. For each
   possible grant it computes the debit from the bits. The
   [library](https://gcc.gnu.org/onlinedocs/gcc-15.2.0/libstdc%2B%2B/api/a00737_source.html#l01452)
   can buffer a subproblem of length `n` for `n` moves plus one per
   waiting record. Without enough space, add the costs for the halves
   and rotate the adjacent groups. With group sizes `a` and `b` this
   costs `3 × (a + b − gcd(a,b))` moves for our move-only type.
   Trivial subproblems cost zero. Constructing a nonempty temporary
   buffer of size `s` adds `s + 1`.
2. For every input the model writes a closed Lorenz pool. The pool
   tries the scratch requests and spends the selected `Moves` debit.
   Two cells hold the scratch array header and quota purse. For
   settlement the pool releases the scratch before splitting the fee.
   [`lorenz explore`](../../../docs/Pool.md) computes the intervals.
   It finishes all predictions before the first native call.
3. [The native driver](measure.cpp) calls the installed standard library.
   It records requests at the allocation boundary and counts move
   constructors and assignments. It also checks predicate count,
   partition point, order and identity of every output record.

For each build, **all 46,138** combinations of bits and capacities
matched. This includes every integer capacity from zero through one
past the input length. A strict peak exceeds **both** endpoint costs.

| Input set | Strict interior peak | Peak excluding setup |
| --- | ---: | ---: |
| Exhaustive short cases | 838 / 1,023 | 665 / 1,023 |
| Larger patterned cases | 36 / 54 | 30 / 54 |

The shortest example including setup was `011`. Its costs at zero
through three slots were 6, 8, 9 and 8. Ignoring setup, the first
example was `0001`, with costs 9, 9, 13, 13 and 7.

**First failure.** At `-O2` with the default allocator assumptions,
input `0` and one slot, we counted the correct two moves but attributed
zero to setup. The move assignment read the grant recorded by the
replacement allocator. [GCC can assume](https://gcc.gnu.org/onlinedocs/gcc-15.2.0/gcc/C_002b_002b-Dialect-Options.html#index-fassume-sane-operators-new-delete)
the allocator does not change that state. Switching to `-O0` or using
`-fno-assume-sane-operators-new-delete` at `-O2` gave two setup moves.
We reran all cases at both levels with the latter flag. No predicted
price or test case changed.

## Repeat

Use the source tree, Python 3.10+, GCC and libstdc++ 15.2.0. Other
implementations are free to choose different strategies. From the root
after `lake build lorenz`, run

```sh
tool=experiments/review/partition
lorenz=.lake/build/bin/lorenz
python3 -B "$tool/replay.py"
work=$(mktemp -d)
python3 -B "$tool/replay.py" --client 0001 > "$work/four.lor"
"$lorenz" explore "$work/four.lor" 2
"$lorenz" require "$work/four.lor" 30 0 --spends Moves=0..12
```

For `0001` including setup, the pool spends 9, 11, 16 or 12. With the
two header cells, six cells is the least threshold that works for
**every larger pool**. Two and three cells also fit individually.

## What this establishes

[The profile theorem](../../../Lorenz/Profile.lean) covers the Lorenz
client. The Python recurrence supplies a price to each branch, so a
short Python table would suffice for this one call. The model has all
the input bits. It does not predict from length alone. The connection
to C++ is empirical. Allocation latency, predicate time, stack size,
the cost to build the profile and the pool's own step price are separate
from the move allowance. The scratch is released on return. For
consecutive calls with the same available capacity we could just add
the debits. Retaining data between calls would change the next grant.

## After seeing the results, can the host just pick an endpoint?

There are two different questions here.

- **Is every intermediate grant safe?** Testing only the endpoints
  missed an interior peak on 874 of 1,077 inputs.
- **Can I choose one cheap grant?** Suppose the host can withhold
  scratch and already knows both endpoint costs for this input. In
  that case use the cheaper of zero and full capacity as the baseline.

| Same inputs | Total moves, cheaper endpoint | Total moves, best grant | Inputs improved |
| --- | ---: | ---: | ---: |
| Short | 15,422 | 15,419 | 3 / 1,023 |
| Patterned | 54,467 | 54,467 | 0 / 54 |

For `01110001` both endpoints cost 21. Only four through seven scratch
slots fit 20 moves. We deliberately magnified this exception by repeating
**each bit** 512 times. This is a constructed follow-up. The resulting
4,096 records need 10,752 moves at zero slots, 9,729 at 2,048 and
10,241 at full capacity. Both native builds matched the prediction at
all 4,098 probed capacities. With a 10,000-move allowance the host must
offer between 2,048 and 4,095 slots.

Repeat the [endpoint control and the constructed test](choices.py)
with `python3 -B experiments/review/partition/choices.py`.
To see the difference between choosing a grant and requiring every
larger grant to work, try this after the setup above.

```sh
python3 -B "$tool/replay.py" --client 01110001 > "$work/eight.lor"
"$lorenz" explore "$work/eight.lor" 2
"$lorenz" require "$work/eight.lor" 30 0 --spends Moves=0..20
```

`explore` shows the affordable interval at six through nine **pool
cells**, including the two owners. The final command reports no
sufficient threshold because ten cells and larger cost 21 moves.
This distinction already follows from the existing commands. We have
little evidence for adding a separate grant optimizer.

## Can the caller decide from length alone?

**No single grant buys a 10,500-move guarantee at length 4,096.**
Two inputs from the original test suffice to show this.

| Grant offered | Input that breaks the allowance | Least moves over those grants |
| --- | --- | ---: |
| 0 through 4,095 | Alternating, starting with a waiting record | 11,265 |
| 4,096 or more | All waiting | 12,289 |

At full capacity the recurrence gives a simple bound. For a suffix
of `m` records, setup costs at most `m + 1` and the buffered partition
costs at most `2m`. At length `n`, `3n + 1` therefore suffices, and the
all-waiting batch attains it here. The lower allowance on the first
table relies on knowing the readiness bits in advance.

For a fixed input with price `f(s)` at grant `s`, a caller that can
withhold scratch can choose the least price among `s ≤ capacity`.
Adding options can only lower that minimum or leave it unchanged.
A caller required to accept **any grant at or above a minimum** must
cover the highest price across that whole range. This is the question
answered by [`require`](../../../Lorenz/Require.lean). If only the
length is known, each offered grant must also cover all inputs of
that length.

Run `python3 -B experiments/review/partition/test_profile.py -v` to
replay the two short threshold decisions and these length witnesses.
This fast check uses the Lorenz executable. Repeating the native
comparison above needs the specified C++ library.
