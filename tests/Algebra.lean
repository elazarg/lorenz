import Lorenz.Wasm.Rewrite

/-! Check the case splitter without an external optimizer. -/
namespace AlgebraTests
open Lorenz.Wasm.Kernel

private def x : Term := .var 0
private def y : Term := .var 1

-- The escape decoder can test phase one before phase zero. After
-- splitting on zero, the extra test may have two identical outcomes.
private def value : Term := .select (.bin .eq x (.lit 0)) (.lit 0) x
private def decoded : Term := .select (.bin .eq y (.lit 0)) value (.lit 0)
example : same decoded (.select (.bin .eq y (.lit 1)) (.lit 0) decoded) := by decide
example : same decoded (.select (.bin .eq y (.lit 1)) (.lit 1) decoded) = false := by decide

-- A chain of integer divisions uses the full product of the constants.
-- A wrapping product of 65537 and 65539 would give a nonzero answer.
example : same (.bin .div (.bin .div x (.lit 10)) (.lit 10)) (.bin .div x (.lit 100)) :=
  by decide
example : same (.bin .div (.bin .div x (.lit 65537)) (.lit 65539)) (.lit 0) := by decide
example : same (.bin .div (.bin .div x (.lit 65537)) (.lit 65539))
    (.bin .div x (.lit 262147)) = false := by decide
example : same (.bin .mod x y) (.bin .sub x (.bin .mul (.bin .div x y) y)) := by decide
example : same (.bin .mod x y) (.bin .sub x (.bin .mul (.bin .div x y) x)) = false := by decide

private def clipped (a : Term) : Term :=
  let q := Lorenz.Scalar.Term.bin .div a (.lit 10)
  let d := Lorenz.Scalar.Term.bin .mod a (.lit 10)
  .select (.bin .eq q (.lit 0)) (.bin .min d (.lit 15)) (.bin .min q (.lit 15))

private def optimized (a : Term) (bound : Lorenz.Wasm.Word) : Term :=
  let q := Lorenz.Scalar.Term.bin .div a (.lit 10)
  .select (.bin .lt a (.lit bound)) a (.select (.bin .lt q (.lit 15)) q (.lit 15))

example (env : Lorenz.Wasm.Env) : (clipped x).eval env = (optimized x 10).eval env :=
  same_sound (by decide) env
example : same (clipped x) (optimized x 11) = false := by decide
example : same (.bin .add (clipped x) (clipped y))
    (.bin .add (optimized y 10) (optimized x 10)) := by decide
example : same (.bin .sub (clipped x) (clipped y))
    (.bin .sub (optimized y 10) (optimized x 10)) = false := by decide

-- A group of comparisons is decided together. In the branch x > y the
-- unsigned x cannot be zero, so a zero test there can disappear.
private def flag : Term :=
  .select (.bin .le x y)
    (.bin .add (.bin .eq x y) (.bin .mul (.bin .ne x y) (.lit 2)))
    (.select (.bin .eq x (.lit 0)) (.lit 9) (.bin .min x y))

private def packed (n : Lorenz.Wasm.Word) : Term :=
  .select (.bin .gt x y) y (.select (.bin .eq x y) (.lit 1) (.lit n))

example : same (.bin .lt x y) (.bin .gt y x) := by decide
example : same (.bin .lt x y) (.bin .ge y x) = false := by decide
example : same flag (packed 2) := by decide
example : same flag (packed 3) = false := by decide

private def pair (count : Term) : Term :=
  .bin .bor (.bin .shl x count) (.bin .shr x count)

private def guarded (n : Lorenz.Wasm.Word) : Term :=
  .select (.bin .lt y (.lit n)) (pair (.bin .band y (.lit 31))) (.lit 0)

example : same (pair y) (guarded 32) := by decide
example : same (pair y) (guarded 33) = false := by decide

private def double : Nat → Term
  | 0 => .lit 0
  | n+1 =>
    let a := double n
    .bin .add a a

-- Only the guard proves that each remainder equals x. Identical
-- leaves would collapse without exercising the case-depth limit.
private def chain (n : Nat) : Term :=
  (List.range n).foldr (fun i rest =>
    let k : Term := .lit (BitVec.ofNat 32 (i+2))
    .select (.bin .lt x k) (.bin .mod x k) rest) x

def limits : IO Unit := do
  unless Algebra.same (chain 15) x do throw (IO.userError "lost a shallow case split")
  if Algebra.same (chain 16) x then throw (IO.userError "unbounded case splitting")
  if Algebra.same (double 96) (.lit 0) then throw (IO.userError "unbounded algebra check")

end AlgebraTests

def main : IO Unit := do
  AlgebraTests.limits
  IO.println "Piecewise word comparison checks passed"
