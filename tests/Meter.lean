import Lorenz.Borrow
import Lorenz.Plugin.Meter
import Lorenz.Stream.RowAccess

/-! Compare the path meter with executable reference receipts on small
inputs. The large live branches are only run with a small allowance. -/

open Lorenz
open Scalar (Word)

-- Removing a pending write-back saves only the five instructions on
-- a hit. The index, both guards and the miss path have identical cost.
section
open Plugin

example {e : Wasm.Expr} (rs : Stream.Readers) (s : Plugin.State) (old hit : Nat) {k w : Word}
    (key : e.eval s.env = some k) (ok : s.sink.pending? k.toNat = some w) :
    let before := (Code.update e old (some (.get old)) hit).meter rs s
    let after := (Code.update e old none hit).meter rs s
    before.1 = after.1 ∧ before.2 = {after.2 with ops := after.2.ops + 5} := by
  simp [Code.meter, Code.meterWith, key, ok, Wasm.Expr.eval, Wasm.Expr.spent, Wasm.store,
    Stream.Sink.put_pending ok, Wasm.Cost.enter, readHit, updateHit]
  rfl

example {e : Wasm.Expr} (rs : Stream.Readers) (s : Plugin.State) (old hit : Nat) {k : Word}
    (key : e.eval s.env = some k) (ok : s.sink.pending? k.toNat = none) :
    (Code.update e old (some (.get old)) hit).meter rs s =
    (Code.update e old none hit).meter rs s := by
  simp [Code.meter, Code.meterWith, key, ok]

end

private def kernel (src : String) : IO Loan.Func := do
  let "fn" :: tokens ← IO.ofExcept (Scalar.lex src) | throw (IO.userError "expected fn")
  let (f,rest) ← IO.ofExcept (Loan.parse [] [] tokens)
  unless rest.isEmpty do throw (IO.userError "trailing kernel tokens")
  return f

private def stream (src : String) : IO Stream.Func := do
  let "stream" :: tokens ← IO.ofExcept (Scalar.lex src) | throw (IO.userError "expected stream")
  let (f,rest) ← IO.ofExcept (Stream.parse [] tokens)
  unless rest.isEmpty do throw (IO.userError "trailing stream tokens")
  return f

private def exactCharge (label : String) (work : Nat) (meter : Nat → Bool) : IO Unit := do
  unless meter work && meter (work+1) do
    throw (IO.userError s!"{label} refused its actual charge {work}")
  if work > 0 && meter (work-1) then
    throw (IO.userError s!"{label} accepted less than {work} steps")

private def small : IO Unit := do
  let edit ← kernel "fn bump(mut array a, word cap) steps infer {
    for x in a { if x > cap { set x = x + 1; } }
  }"
  let emit ← stream "stream keep(mut array dst, array src, word cap) steps infer {
    for x in src { if x > cap { emit dst x; } }
  }"
  let values : List (List Word) := [[], [0], [7], [1, 5, 7, 1]]
  for xs in values do
    for cap in [0, 4, 7] do
      let editWork := (edit.execute xs [] [cap]).2.steps.peak
      exactCharge "bump" editWork (edit.fitsSteps xs [] [cap])
      let emitWork := (emit.pass [xs] [cap]).2.steps.peak
      exactCharge "keep" emitWork (emit.fitsSteps [xs] [cap])

private def sourceLengths : IO Unit := do
  let edit ← kernel "fn product(mut array a, array xs, array ys) returns word steps infer {
    let total = 0;
    for x in xs { for y in ys { set total = total + x * y; } }
    return total;
  }"
  let big : List Word := List.replicate 512 1
  -- The uniform quote exceeds the host checker's limit. Exact work uses
  -- one outer probe and one inner setup per x, then seven ticks per pair.
  unless edit.cost 512 == 5 + 512 * (2 + 7 * 512) do
    throw (IO.userError "unexpected uniform product price")
  for (xs,ys) in [(big, [1]), ([1], big), ([1], [1]), ([], big), (big, [])] do
    let ticks := 5 + xs.length * (2 + 7 * ys.length)
    for dst in [[], big] do
      exactCharge "product" ticks (edit.fitsSteps dst [xs,ys] [])
  let search ← kernel "fn cut(mut array a, array xs) returns word {
    let pos = 0; partition item in xs while item < 3 into pos; return pos;
  }"
  for xs in [[], [2], [1,2,3,4], [4,1,3], big] do
    exactCharge "partition" (6 + 4 * Loan.bits xs.length) (search.fitsSteps big [xs] [])

private def skipped : IO Unit := do
  let xs := List.replicate 600 (1 : Word)
  let edit ← kernel "fn k(mut array a, word go) steps infer {
    if go { for i in 0 .. len(a) { for j in 0 .. len(a) {} } }
  }"
  let emit ← stream "stream outer(mut array dst, array src, word go) steps infer {
    if go { for i in src { for j in src { emit dst j; } } } else { emit dst 42; }
  }"
  unless edit.cost xs.length > 250000 && emit.cost xs.length > 250000 do
    throw (IO.userError "the branch tests must exceed the default per-edit work limit")
  exactCharge "skipped kernel" 2 (edit.fitsSteps xs [] [0])
  exactCharge "skipped stream" 4 (emit.fitsSteps [xs] [0])
  if edit.fitsSteps xs [] [1] 5000 || emit.fitsSteps [xs] [1] 5000 then
    throw (IO.userError "an unfunded live quadratic branch entered the program")

def main : IO Unit := do
  small
  sourceLengths
  skipped
  IO.println "Loan and stream step meters passed"
