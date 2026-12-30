# Expressions and prices

Lorenz measures abstract steps, additional live cells and simultaneous call
frames. The quantities describe one call, including work its helpers do.
The step **grant** is what must be available to open every gate. The
**debit** is what the caller has spent by the end. A refusal can require
a much larger grant than its debit.

## Word expressions

[One parser](../Lorenz/ScalarParse.lean) handles expressions in helpers,
fixed-length loans, streams, procedures and named pools. The structural
frontend instead takes literal operands for individual instructions.
Each row below binds more tightly than the row above it.

```text
expression  = union [ ("==" | "!=" | "<" | "<=" | ">" | ">=") union ]
union       = xor { "|" xor }
xor         = intersection { "^" intersection }
intersection = shift { "&" shift }
shift       = sum { ("<<" | ">>") sum }
sum         = product { ("+" | "-") product }
product     = unary { ("*" | "/" | "%") unary }
unary       = ("-" | "~" | "!") unary | atom
atom        = numeral | path | "(" expression ")" | "len(" path ")"
            | name "(" [ expression { "," expression } ] ")"
path        = name { "." name }
```

Repeated binary operators at one level associate left. Use parentheses
for a second comparison. Decimal and hexadecimal literals must fit in
32 bits. A path must name a word visible in this scope. The enclosing
construct determines which array lengths and record fields are visible.
Indexed loads use the enclosing language's checked access rules.
`min` and `max` take two arguments. `select` evaluates all three arguments.
Other calls resolve to visible word helpers. See [word semantics](Scalar.md#rules-for-words)
for wraparound, shifts and zero divisors.

## Reading a charge

For a buffer of length `l` and capacity `c`, the footprint is `1+c`.
The extra cell belongs to the owner. For a reservation of width `w` that
needs a new backing block, let `r = max(l+w, 2*c)`. The entire new block
must fit while the old one is live. A successful allocation releases
the old block only after the copy.

The table gives the charge at each operation. Add evaluated operands
unless the row already includes them. A single number in the steps column
means equal grant and debit. The cells column gives the change in occupied
storage, with temporary peaks stated separately. Only calls marked with
a frame increase call depth.

| Operation | Steps | Cells or frame |
|---|---|---|
| Word literal or read, including an available length | 1 | 0 |
| Word operator, including `min`, `max`, `select` | 1 plus all operands | 0 |
| Word helper | Arguments plus body | 0 |
| Helper write or return | 1 plus expression | 0 |
| Register equality or inequality with a literal in a helper, loan or stream | 1 for the branch test | 0 |
| Other helper test or named pool `if` | 1 plus expression | 0 |
| Helper `repeat` | 2 for setup, 1 per visited iteration plus body | 0 |
| [`if fits resume` or `if fits cancel`](Resumption.md) | 4 for reading the handle size, constant, comparison and branch | 0 |
| Named `repeat` or bounded read-only traversal | 1 per scheduled visit plus any executed body | 0 |
| Named `array` or saved `word` | 1 plus any initializer | +1 |
| [Grant a quota](Quotas.md), including an empty one | 1 | +1 |
| Split successfully | 2 plus amount expression | +1 |
| Split refused for lack of units | 1 plus amount expression | 0 |
| Merge, spend or return a quota at pool exit | 1 | −1 |
| Named `set` or saving a returned word | 1 plus any expression | 0 |
| Drop an array or saved word | 1 | −(1+c) or −1 |
| Push with spare capacity | 1 | 0 |
| Push when full | 2+l | peak max(1,2*c), then release c |
| Trim, even when empty | 3 | 0 |
| Inspect last | 2 | 0 |
| Pop | 2 if empty, 5 on success | 0 |
| Named checked read | 1 plus index expression | 0 |
| Structural `testLen` | 2 | 0 |
| Structural `loanGate k` | grant k plus l if full, debit 0 | 0 |
| Reservation already fits | 2+w | 0 |
| Reservation grows | 2+w+l | peak r, then release c |
| Reservation refused | grant 2+w+l, debit 2 | 0 |
| Finish the prepaid write | 0 plus any value expression | 0 |
| Cancel a pending write | grant 0, debit −w | Keep the backing block |
| Procedure, structural or pool-to-kernel call | 1 plus arguments and body | +1 frame during call |
| Loan assignment, store, general test or return | 1 plus expression and address costs | 0 |
| Loan load, break, next or swap | 1, 1, 1 or 3 plus any address costs | 0 |
| Loan loop | 1 for setup plus optional limit, 1 per visit plus body | 0 |
| Stream scan | 1 to open, 1 per single or 2 per paired visit, plus merge comparison when present | 0 |
| Stream literal `repeat` | 1 to open, 1 per visit plus body | 0 |
| Stream computed `repeat` | 2 plus expression to open, 2 per attempt plus any entered body | 0 |
| Stream write, emission, return or general test | 1 plus expression | 0 |
| Stream checked lookup | 2 plus expression | 0 |
| Pool-to-stream call | 1 plus arguments and plan, any reservation, then arguments and second pass on success | +1 frame during call |
| Structural grouping, projection, match, loop control | 0 | 0 |

In named source, `reserve a 3 { … } else { … }` spends one step evaluating
the literal width. `issue a 3;` embeds it in the primitive at no extra
cost. When a computed width exceeds its declared limit, the program
takes the refusal arm before attempting a reservation.
A named `push a 1;` charges one tick for the literal as well as the push.
A structural `push 1;` embeds the literal directly. For example, creating
an empty array, pushing one literal and dropping the array in a named pool
costs **5 steps** and needs **2 cells**.

[Loan address charges](Loan.md#prices-and-guarantees), [stream scans](Stream.md#reading-prices)
and [word branches](Scalar.md#reading-the-price) specify the special cases.
The [store interpreter](../Lorenz/Store.lean) and [reservation semantics](../Lorenz/Buffer.lean)
determine exact storage transitions. `funding` reports one path. `check`
also considers branches that a specific pool size might never take.
The [amortized calculation](../Lorenz/Offer.lean) can cover a push with four
steps and three cells by accounting for the potential on the input and
output. These figures are for the primitive alone.

## Sizes at a call

The [local checker](../Lorenz/LocalPrice.lean) follows initialized lengths
and pending widths through the ownership operations. A fixed-length loan
uses the maximum of the bounds on its target and its readers. A stream
uses the maximum over its readers for each pass. A repeated reader does
not increase the maximum. A procedure's public polynomial instead uses
the sum of the input lengths and pending widths, plus its declared growth.

For a [stream call](Stream.md#pricing-a-call) without `upto`, the
public allowance carries a capped affine width evaluated at the entry
size. Add this width to the size before pricing a later operation.
[The proof](../Lorenz/StreamPrice.lean) charges each such slot three
steps and three cells. It covers the original call on every input,
including a refused reservation.

The linked `price` of a procedure starts that analysis with the size
supplied by the caller. Each live input buffer and pending width is
bounded by that size. Spare capacity, active alternatives and scalar
values remain unknown. On the linked body, a stream can therefore
reserve at most the smaller of its output bound and the call's `upto`
limit. [`Procedure.quote_le`](../Lorenz/Pool.lean) proves that no
component exceeds the earlier estimate from the structural and public
prices. Both calculations include dispatch. At size zero, `bookPair` in
[paired booking](../examples/paired-booking.lor) costs at most 10 steps,
five extra cells and one frame on the linked body. Its public ceiling
remains 20 steps, 15 extra cells and one frame.

For example, sorting a two-word array can use a bound of two even with
an unrelated 64-word array live. If a buffer's length is unknown the
checker can use the enclosing size bound. Dropping the last array resets
the size and potential bounds to zero, even if a saved word or quota
remains live. The fixed cells of those owners still count.

Both arms of a branch are priced. Only reachable exits need to contribute
observations to the continuation. A loop uses a common bound for all
visits. The checker either propagates the observations through the visit
count or proves that a proposed bound survives every pass. If that check
fails, it forgets the proposed facts. In particular, a loan inside a
loop that grows its array cannot rely on the length at the first visit.

## Storage across visits

A successful split acquires a cell and merging its share releases one.
A refusal needs neither. Taking separate maxima for the split and the
two arms can charge an extra cell on every visit to a loop.

For a named `repeat` or `for x in a upto N`, find the range of fixed
storage needed by the types at the loop boundary. A counted read keeps
the array and a hidden word counter live, including on empty probes. That counter
is a frame word and costs no cell. A saved word, quota, array header or pending
array header costs one cell. Words in a frame cost zero. Add the two
ranges for a product. For a choice use the smaller minimum and larger
maximum of the arms. The [resource view](Modules.md#prices) of a sealed
owner gives its range and whether it can hold arrays.

Suppose the fixed part can occupy between `a` and `b` cells. Across
**any number of visits**, a switch between alternatives can leave at
most `b − a` extra fixed cells in use. Put that amount aside once.
The rest of the change comes from arrays. A visit with growth `g`
adds at most `g` to logical length and `2*g` to total backing capacity
plus potential. Set `d = 3*g` if the boundary can contain arrays,
otherwise `d = 0`. A loop that only removes items can reuse storage
even if its arrays retain their backing blocks.

The [checker](../Lorenz/Storage.lean) computes two bills. One uses the ordinary
sequence rule for all visits. The other starts with the fixed reserve,
then charges a peak of `max(ordinary visit peak, d)` and a net increase
of `d` per visit. Use the smaller peak of the two bills and the smaller
net increase, independently. Every visit still costs work. The
[proof](Verification.md#libraries-and-replacement) covers arbitrary
conforming providers. See the hand calculations for a
[batch](Portable.md#price-a-batch) and a
[production line](Portable.md#price-a-production-line).

## Diagnosing a denial

`run` and `trace` stop at the first operation that cannot be paid.
The message gives its local need and available balance. A second
amount in parentheses accounts for the prefix that reached it. For an
expensive word expression, a bounded check can establish a shortfall
before the exact charge is known.

A different initial pool can change earlier decisions. Use `explore`
to see the first usable size after each gap, or `require` for a
threshold covering every larger pool. The [reference
proof](Verification.md#what-a-refusal-establishes) distinguishes a
denial from an ordinary reservation refusal.

## Checker limits

- [Evaluation](../Lorenz/Evaluate.lean) starts with 6,000,000 work units per
  run or sweep. A primitive or explicit structural tick takes one unit.
  Push, trim and append operations on lists also spend one unit per pair
  of old words (rounded up), plus one per word in a reserved suffix being
  written. These costs affect checker work only.
- Each edit must fit within 250,000 steps and the remaining work allowance.
  A static ceiling can establish this directly. Scalar expressions, loans
  and streams can instead check the executed path against the limit and
  remaining draw. Argument expressions for loans and streams are prepaid
  at their declared price. The actual edit charge is then debited once.
  A checker limit can leave a statically funded program inconclusive.
- [Sweeps](../Lorenz/Scan.lean) can advance across 4,096 changes in reservation
  outcomes. A refusal-free prefix can be reused across larger sizes.
  Exhausting a limit leaves the query inconclusive.
- The linked and portable prices of a named block are each limited to
  16,384 expression nodes.
  [Polynomial comparison](Loan.md#prices-and-guarantees) has its own
  131,072-unit expansion limit. A source ceiling beyond this limit can
  fail before the comparison.
- Pools allow 64 [quota grants](Quotas.md) and 64 spending claims.
  The portable analysis shares one symbolic pass across all names.
  Its [word analysis](../Lorenz/WordFlow.lean) visits up to 63 nodes
  of an expression and skips user helpers. It can inspect just the
  selected arm of a `select` when the test is known. The interpreter
  always evaluates and charges both operands.
- The optional [portable output analysis](Verification.md#portable-releases)
  follows the most recent 64 drops. For an array it can keep a repeated
  block of up to 64 terms and a literal tail of up to 64 terms. An exact
  length permits reconstruction of up to 4,096 words per array, the limit
  for a single command-line argument. The pass has its own symbolic
  allowance so tracking words cannot reduce the budget for analyzing payments.
- The [procedure fact checker](Postconditions.md) allows up to 64
  normalized clauses, 64 comparisons per exit guard, 64 words per
  exact suffix, 128 alternative shapes and 128 independent upper
  bounds per observation. Numeric equality counts twice. Sequence
  equality counts once. For each
  distinct entry guard and input alternative the checker divides 131,072
  analysis units among subterms, branches and loop visits. A call uses
  its published facts in one unit. An upper-bound proof may also split
  once at a threshold, adding up to two analyses per clause and input
  alternative. Losing precision can leave an exit or amount unproved.
- A compiled procedure carries a [checked summary](../Lorenz/Block.lean).
  When a linked core tree exceeds 65,536 nodes counting repeated calls,
  the static checker uses its amortized summary and `price` for a procedure
  reports only the published bound. This avoids expanding shared callees.
  The portable size calculation uses the cached allowance when the flow
  weight exceeds 131,072. Here a published procedure counts once and a
  loop includes the weight of all scheduled visits.

These are conservative limits on parts of the compiler. They can prevent
an answer even when a valid Lorenz budget exists. They give no bound on the
host time or memory consumed by a unit of work.
