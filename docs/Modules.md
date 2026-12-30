# Source libraries

Write `use "relative/path";` before declarations. A single optional
`export` list follows all imports and precedes every declaration,
including `linear`. It selects the public names across all categories. For example, a library
named `offset.lor` can keep its normalization helper private.

```v
export addOffset;

fn normalize(word x) returns word steps infer ensures result <= 15 {
  return min(x, 15);
}

fn addOffset(word x, word base) returns word steps infer {
  return base + normalize(x);
}
```

A file in the same directory can use the public helper.

```v
use "offset.lor";

pool {
  array out;
  push out addOffset(23, 4);
  drop out;
}
```

The loader checks each file against its own imports. It checks private
definitions too. Every call resolves to an earlier visible declaration,
and the resolved body keeps its original bindings after export filtering.
Two dependencies may use the same private helper name. Without an
`export` list a file publishes all local and imported public names. A list
can select imported names for re-export. The loader rejects missing,
duplicate or ambiguous names.

Relative paths resolve from the importing file's canonical parent.
Each load gets a fresh cache indexed by canonical path. When two imports
share an ancestor, its public name retains its defining path. The two
references resolve to one definition. A different provider declaring
the same visible name creates an ambiguity even if its source matches.

Libraries can declare [linear types](Pool.md#private-representations) before
pure word functions, fixed-length array loans and
streams. Use `fn` for words or loans and `stream` for output streams.
Procedures may follow these definitions and can also be imported. Only
the root file can end in a pool. A pool file cannot specify an export list.

## Prices

Run the examples from the repository root after `lake build`.

```sh
.lake/build/bin/lorenz price examples/words.lor score 0
.lake/build/bin/lorenz price examples/codec.lor encode 4
.lake/build/bin/lorenz price examples/gather.lor gather 3
```

```text
word score steps=130 result<=15
loan encode n=4 steps=37
stream gather n=3 pass_steps=29 width=3
```

Use `lorenz interface LIBRARY` to see all public declarations with
parameter and result types, prices, measures, sequences, resumption methods and
[procedure postconditions](Postconditions.md). This view omits bodies,
private definitions and the representation of opaque owners. It is
written for callers. The provider check can also see private layout and
measure paths. Equal listings alone do not establish compatibility.
`check` prints a compact version with the same call signatures. A word price
covers the function body. For a loan, `n` bounds the initialized lengths
of the target and each reader. For a stream, it bounds reader lengths.
A stream reports work for one pass and the maximum number of emitted
words. A pool accounts for call overhead, reservation and any additional
passes. See [word helpers](Scalar.md) and [streams](Stream.md).

Use `lorenz interface LIBRARY --resources` to include one extra line per
public owner type. For example, a sealed type might show
`resources fixed=1..3 arrays=yes quotas=[A,Z]`. Every value needs
between one and three cells apart from array backing blocks. Some
alternative can hold an array or pending reservation. Its representation
can contain quotas named `A` and `Z`. This view deliberately reveals
these aggregate properties, including those of private types under a
seal. It combines all alternatives and gives each name once, in sorted
order. Field positions, hidden type names, counts of each quota, actual
balances and selected alternatives remain private. The replacement
check still requires compatible representations.

## Publishing a price

A caller uses the published bound. The provider chooses how to set it.

| Declaration | Check performed | Public price |
| --- | --- | --- |
| `steps infer` | Infer the price | Inferred price |
| `steps at_most P` | Prove the inferred price fits P | Inferred price |
| `budget steps P` | Prove the inferred price fits P | P |
| Stream [`budget infer`](Stream.md#infer-prices-in-reader-lengths) | Check separate reader prices against each uniform estimate | Inferred work and width, using a uniform fallback for either |
| Stream `budget steps P width W` | Also prove the emission bound fits W | P per pass and W words |

For example, save this library as `before.lorlib`. Make a second copy
called `after.lorlib` with `return x + 0;` in the first function.

```v
fn ident(word x) returns word budget steps 20 ensures result == x { return x; }
fn twice(word x) returns word steps infer { return ident(ident(x)); }
```

```sh
lorenz=.lake/build/bin/lorenz
"$lorenz" interface before.lorlib
"$lorenz" price after.lorlib ident 0
"$lorenz" check after.lorlib --against before.lorlib
```

Both versions publish 20 steps for `ident` and 42 for `twice`.
The first implementation of `ident` needs two steps and the second
needs four. With `steps at_most 20` both bodies pass the local check,
but the second price exceeds the first. `price` prints the published
price first. A separate inferred line shows the body's estimate at that
size when it differs. This estimate can itself include public calls.

Word helpers use a constant P. Loans and streams can use the same
[polynomial syntax](Loan.md#prices-and-guarantees) as step ceilings.
Streams may also publish prices in [individual reader lengths](Stream.md#reading-prices).
The replacement checker compares lengths by argument position so
renaming a reader preserves its price. It checks each product's
coefficient, including the constant. Two prices can agree at every
common size and still disagree when one reader is empty. Replacing
a uniform price with an indexed one only needs the common-size check
because each length is at most `n`. The reverse requires evidence
for unequal lengths. A [plugin client](Plugins.md#set-a-portable-price)
can fix either form of price across a swap.

Procedures publish a [complete resource budget](Pool.md) with growth,
cells and frames. The [worksheet](Portable.md) explains the accounting
when combining procedure budgets in a pool.

### Charging for one exit

A procedure can cap the step debit on a named result tag. Write these
clauses after the optional budget and before the `ensures` clauses.

```v
proc send(Worker job, word message) returns ((Worker | Worker) job)
    on job.right debit <= 7
    ensures job.right.sent == job.sent
```

This is an excerpt from the [worker](../examples/quotas/worker.lorlib).
`job.right` is the refusal. The debit includes dispatch and equals
`net steps + output potential − input potential`. A refusal here
returns the identical worker, so this is just the net charge.
The caller still supplies the peak. The [failover procedure](../examples/quotas/failover.lorlib)
uses the refund only on refusal, when it needs to call the backup.

The clause accepts a nonnegative integer and a tag such as `x.left`
or `x.right.left`. Each declaration may give up to 64 distinct tags.
For each promised tag, a replacement must publish a bound no larger
at the same named path. An inactive tag gives the caller no credit.
A separate data or progress guarantee specifies what the result means.

The ordinary estimate remains available without these clauses.
A requested tighter bill can trigger a separate analysis of the
possible exits. It follows at most 128 alternatives at each split
and uses a finite work allowance. A loop uses its aggregate price
and forgets the result shape. If the analysis cannot establish the
bill or a promised debit, the declaration fails. See [the proof and
controls](Purchase.md) for the boundary between a computed estimate
and a checked public promise.

## Checking replacement

Run `lorenz check NEW --against OLD` on two declaration-only libraries.
The reference file must publish at least one name. Neither file can
contain a pool.

Every public declaration in the old library needs a replacement with
the same name and function kind. Extra exports are allowed. Word helpers,
loans and streams can rename parameters while retaining word and reader
counts and the return shape. Procedures must preserve the full lists
of named parameters and results. A public linear type must retain its
name, representation and each public observation at the same resolved
position with the same kind (`measure` or `sequence`). The provider can add
observations or change their declaration order. Re-exporting a type
includes its public observations. Only its
declaring module can seal or open it.

| Kind | Required upper bounds |
| --- | --- |
| Word | Body steps and published result ceiling |
| Loan | Body steps at every length |
| Stream | Work for one pass and output width at every length |
| Procedure | Growth, steps, cells and frames including dispatch |

Loan replacements may give up write access. A client of a [read-only
loan](Loan.md#read-only-loans) can rely on the primary array's contents
and can use it as a reader too. Its replacement must retain that guarantee.
This also applies when a mutable body happens to make no writes today.

The checker also compares [procedure clauses](../Lorenz/Post/Compare.lean).
Each old `ensures` needs a matching declaration on the same named
result path. A replacement can raise a lower bound, reduce an upper
bound, reorder clauses and add guarantees. Numeric equality requires both
directions. Symbolic comparisons preserve the input path and public name.
For example, `ensures a.length >= a.length + 2` implies
`ensures a.length >= a.length + 1`. Upper bounds have the reverse order.

A [sequence equality](Postconditions.md#preserving-initialized-words)
requires the same input and result names and paths. A suffix also
requires the same ordered words and argument names. Literal words are
compared by value. An implementation
that preserves only the lengths cannot replace a provider promising
`ensures a.right.contents == a.contents`. Keep any explicitly declared
length clauses when adding the stronger data promise. Replacement
checks the named clauses individually.

A replacement must keep each required or excluded tag. For example,
`ensures !job.right.right` rules out the entire path. Replacement
checks for the same kind of promise on the same path. The checker
can use `!a.right` to prove `a.left` in a wrapper over a binary choice,
but it does not equate those two declarations during replacement.
A provider may broaden a guard on the
same named input measure by lowering a `>=` threshold or raising a `<=`
threshold. In a conjunction, each condition of the new guard must follow
from a condition of the old guard, matching both public name and resolved
path. The order can change, and a provider can remove requirements. It
may also promise the exit unconditionally.
For instance, `ensures a.left.width >= 3` allows refusal while
`ensures a.left` requires the left arm.

For example, an implementation that always returns one may fit the price
and range of `normalize`. It would give a different value at input five.
To require the exact normalized value, add
`ensures result == min(x, 15)` to its declaration. A replacement must
publish an exact formula that the checker proves equivalent for every
argument list. Exact word formulas are optional. A general transformation
of array contents or a specific delivery outcome needs a separate argument.

The theorem `Lorenz.Modules.against_sound` covers exported words, loans
and streams. [`Lorenz.Named.conforms_sound`](../Lorenz/Provider.lean) covers
procedure signatures, resource bounds and postconditions.
`Replacement.exact_word` proves preservation of published exact results.
`Replacement.loan_readOnly` proves that a replacement for a read-only
loan returns the same array words for all inputs.
`Replacement.word_run`, `Replacement.loan_run` and
`Replacement.stream_run` apply those per-function checks to executions.
Stream costs and widths translate to loan bounds with a proof that
evaluation is preserved. Maxima can match in either arm order.
The polynomial checker can also verify a finite prefix and prove a
coefficient bound for the entire remaining range. A failed comparison
may be inconclusive. No sampling result suffices to accept a replacement.

A [resumable type](Resumption.md) exports its resume and cancel methods
together. A replacement must keep both bindings, even if the replacement
also exports other procedures with compatible prices. The usual procedure
checks apply to each method.

## Portable admission

`lorenz portable FILE` asks whether a pool can run within the declared
budget with **any conforming procedure implementations**. With a bare
`pool { ... }` it prints a sufficient budget. Supply `S C F` to check
a specific step, cell and frame budget instead. A successful budget
covers every cell count at or above its limit. It covers charged
refusals as well as successful reservations.

```sh
lorenz=.lake/build/bin/lorenz
b=examples/batch
"$lorenz" portable "$b/recover.lor"
"$lorenz" check "$b/recover.lor"
"$lorenz" require "$b/recover.lor" 26 4 --drops - 42,42
```

The portable budget is 48 steps, 26 cells and four frames. The
concrete provider guarantees the two offsets from seven cells up
with 26 steps and four frames. The gap buys freedom to change
procedures and to take different paths.

Each named `proc` call contributes its public allowance, including
dispatch. This applies inside other procedures as well. The compiler
retains the linked price separately for concrete queries. A wrapper
must cover the public cost even if the original callee is cheaper.
A callee may retain its whole advertised cell peak. A frame is always
returned. The [allowance order](../Lorenz/Allowance.lean) preserves bounds
through sequences, branches, loops and calls. At a `repeat`, the
[storage rule](Prices.md#storage-across-visits) can charge the range
of possible fixed costs once and bound the rest using array growth.
For an isolated procedure, `price` keeps the smaller of the linked and published bounds
for each resource.

The [typed program](../Lorenz/Block.lean) records how to replace a call
by signature. A supplied procedure brings its own compiled dependencies.
An unchanged procedure applies the environment to its nested calls.
[Parsed.portable_sound](../Lorenz/Portable.lean) proves admission of the
same parsed pool under every typed provider environment.
[Procedure.link_obeys](../Lorenz/Pool.lean) preserves declared procedure facts.

[`Parsed.substitute`](../Lorenz/Portable.lean) requires a specification
covering **every direct call** in this client, including both arms
of a branch. Its proof shows each call uses the selected implementation.
Two environments that supply those same bindings produce identical
linked client code. An empty list works only for a client without such
calls. A partial override inside an unchanged wrapper still has the
general admission guarantee above.
[A test](../tests/Imports.lean) compiles a pool once and replaces the
provider inside a wrapper.

This guarantee fixes the client and its other operations, including
direct calls to word helpers, loans and streams. It says nothing about
new source exports conflicting during a rebuild. Use `check` for the
linked header and `relink` for the effect of replacing a file, including
its data promises.

For exact results across several calls, use `publish a;` in the pool
and give the header a `publishes` clause. A provider cannot publish,
including in an unreachable arm. `portable FILE --header` requires the
entire declared promise across provider changes. Use `portable FILE
--published 17 23` to ask for two specific public results independently.

To check the end of the release history instead, ask for
[`portable FILE --suffix 17,23`](Quotas.md#which-drops-count).
This requires the last released array to be exactly `[17,23]`.
An imported procedure can release private buffers. A call therefore
forgets the preceding release history. It preserves the procedure's
public guarantees on the **returned values**. The client can drop those
values and make a claim about the resulting suffix. Use `--drops` when
the whole history matters. `portable` can prove that stronger goal
only if it retains the beginning as well.

For [named quotas](Quotas.md), `portable` also reports a spending
interval for each grant. It follows the declared exit and balance
guarantees at each call. Use `--spends Boards=2,Chips=4` to require
exact spending under all conforming procedure substitutions. A range
such as `--spends Calls=0..2` must contain the entire inferred interval.
[The assembly example](Portable.md#price-a-production-line) has two
compatible providers with different concrete prices.

## Relinking a client

`lorenz relink CLIENT OLD NEW` resolves the old provider by canonical path,
including through transitive imports. It checks the replacement contract
and the original program. It uses the replacement's actual exports,
rebuilds dependent modules and checks the new program against the same
pool header. An added export can conflict with an importer even when
the provider alone passes `--against`. No file is modified. For a concrete data guarantee, give the
pool a `publishes` clause or a `delivers` clause as in [the sample log](Log.md). A `spends` clause
can require exact consumption or an inclusive range, even with no array drops.
Without a header,
relinking checks elaboration and reports the new inferred budget.

For a plugin that changes a single forward scan, [`--same`](PluginReplacement.md#require-identical-behavior-on-every-input)
can also require a proof of unchanged denial and publication for
all input words. Ordinary replacement permits a change in payload.

Relinking redirects every import of the old canonical path before
elaborating the replacement graph. Shared files have one binding
regardless of import order. A replacement which depends directly or
indirectly on the old provider would create a cycle and is rejected.
Replacing a file with itself is allowed. A module present in both loads
must have the same import paths and tokens. File and depth limits also
apply to the combined graph.

The [relink certificate](../Lorenz/SourceClaims.lean) records the original
registry, the source substitution, the rebuilt registry and compatibility
of the provider selected from that rebuilt registry. The client path and pool tokens must match. `Parsed.relink_sound`
then gives the original header guarantee for both programs at every
allowed storage size. A header without either array claim permits different data.

A lower worst-case ceiling can still increase the cost of a particular
exit. The [regression test](../tests/review.py) replaces a costly refusal
arm with a cheap one while making success more expensive. The library
comparison succeeds. The client needs 37 steps on that path and has 31,
so `relink` rejects it. The [batch providers](../examples/batch/README.md)
also illustrate how two implementations meeting the same conditional
promises can differ on a retry after refusal.

For a **Lean** client, [Import.rules](../Lorenz/Imports.lean) exposes
the public fields, growth, resource ceiling, receipt validity,
conservation of owners' resources and declared postconditions.
[An example](../tests/Imports.lean)
proves that a caller can always afford to drop an imported result.
`Import.substitute` takes that client proof and a successful `conforms`
check, resolves the source procedures, and applies `Prog.link_sound`.
A caller can rely on promised exit tags, bounds and sequence equalities.
For example, insertion preserves every word on refusal. To rely on
ordering after success, a Lean client can [require a data law](Refinement.md).
`Import.substituteWith` requires a proof for the provider selected for each
slot. A named pool can also check its own concrete delivery with `relink`.

## Loader limits and tests

Sources are regular UTF-8 files of at most 65,536 bytes. The loader
rejects NULs, absolute import paths, cycles, more than 64 files including
the root, import chains longer than 32 files, over 64 direct imports or
more than 256 visible definitions. Imported paths can use `..`. Run
programs from trusted source trees. The loader does not confine relative
paths to a project directory.

```sh
lake env lean --run tests/Modules.lean
lake env lean --run tests/Replace.lean
```
