# Computing a value at compile time

A `comptime` declaration evaluates a [word expression](Scalar.md) once
while Lorenz elaborates its file. Write `@name` to use the result as a literal.
For instance, the [tile example](../examples/compiler/staged.lorlib) calls
a helper with a loop and an early exit.

```v
comptime tile = chooseTile(93);
comptime mask = @tile - 1;
comptime assert @tile >= 93;
comptime assert (@tile & @mask) == 0;
```

The helper doubles a word until it reaches the request. The assertions
check that the tile is large enough and has a single set bit. Each
assertion must evaluate to a nonzero word. The subsequent function can
use the computed mask both in its contract and in the implementation.

```v
fn lane(word tile) returns word steps at_most 4
    ensures result <= @mask
    ensures result == (tile & @mask) {
  return tile & @mask;
}
```

Run the example after `lake build`.

```sh
lorenz=.lake/build/bin/lorenz
"$lorenz" comptime examples/compiler/staged.lorlib
"$lorenz" interface examples/compiler/staged.lorlib
"$lorenz" target examples/compiler/staged.lorlib --word lane
python3 -B tests/comptime.py
```

The first command shows the actual debit of each computation in the
requested file.

```text
@tile=128 steps=75
@mask=127 steps=3
assert passed steps=3
assert passed steps=5
comptime steps=86 limit=65536
```

The runtime function pays four Lorenz steps, exactly as if its source used
the literal 127. The [tests](../tests/comptime.py) compare public
interfaces, Lorenz prices and complete WebAssembly binaries for both spellings.

## Scope and checking

* Place declarations among the file's word, loan and stream definitions,
  after imports, exports and owner declarations and before procedures and
  the pool. The file limit of 256 helper declarations includes `comptime`.
* A computation can call earlier visible pure word helpers, including
  imported ones. It can use older `@name` values. It cannot refer to
  runtime variables, owners, external services or code defined later.
  `assert` is reserved as a compile-time declaration name.
* Each name is local to that file and must be declared at most once.
  A bare `tile` is still an ordinary identifier. The lexer treats `@tile`
  as one token. Its decimal expansion preserves token positions. Quoted
  paths and comments are untouched.
* An expansion can supply a later literal, including a repeat count, a
  step ceiling or a pool grant. A generated number still has to pass
  every ordinary check for its position. This facility produces only
  unsigned 32-bit values. It cannot generate identifiers or statements.
* Word arithmetic wraps, and `select` evaluates all three arguments.
  Assert relevant conditions, especially for sizes. A failed assertion
  rejects the file.
* Staging uses the linked implementations. Replacing an imported helper
  triggers fresh evaluation. If a computed value changes the pool's
  expanded tokens, `lorenz relink` rejects the change even if the helper
  still conforms to its public price. A library can publish an exact
  result formula when callers need the same value across replacements.

## Evidence and limits

The [evaluator](../Lorenz/Comptime.lean) calls `Expr.runWithin` with the
remaining file allowance. That allowance is 65,536 Lorenz word steps shared
by all declarations and assertions in the file. A statically expensive
loop can succeed on a cheap early exit. Exhaustion produces an
inconclusive diagnostic and no generated value. Each imported file
has its own allowance. `lorenz comptime` reports the requested file only.
It examines declarations, leaving pool admission to `lorenz check`.

A stage records the expression and a proof of its exact result and
debit for every environment. `Stage.literal` establishes equality
with the literal's value. `File.expand_reference` proves that the emitted
token reads back as that value under all three numeric grammars for
words, counts and amounts. `File.exactWork` and `File.paid` bound the sum
of the actual debits. These are bounds on expression evaluation. Parsing,
other compiler work, host memory and elapsed time are outside that meter.
