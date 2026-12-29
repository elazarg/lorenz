import V.Wasm.Rewrite

/-! Equality checks between independently built word computations. -/
namespace AffineTests
open V.Wasm.Kernel

private def x : Term := .var 0
private def y : Term := .var 1
private def scaled : Term :=
  .bin .add (.bin .mul x (.lit 3)) (.bin .mul x (.lit 5))
private def shifted : Term := .bin .shl x (.lit 3)
private def cancelled : Term := .bin .add (.bin .sub scaled shifted) (.lit 7)

-- A successful decision gives the equation with no restrictions on inputs.
example (env : V.Wasm.Env) : scaled.eval env = shifted.eval env :=
  same_sound (by decide) env
example (env : V.Wasm.Env) : cancelled.eval env = 7 :=
  same_sound (y := .lit 7) (by decide) env
example : same scaled (.bin .shl x (.lit 4)) = false := by decide
example : same cancelled (.lit 6) = false := by decide
example : same scaled (.bin .shl y (.lit 3)) = false := by decide

-- Modular coefficients may cancel even when the integer sum is nonzero.
example : Affine.same (.bin .mul (.lit 4294967295) x) (.unary .neg x) := by decide
example : Affine.same (.bin .mul (.lit 65536) (.bin .mul x (.lit 65536))) (.lit 0) := by decide
example : Affine.same (.bin .add (.bin .sub x y) (.bin .sub y x)) (.lit 0) := by decide
example : Affine.same (.bin .shl x (.lit 31)) (.bin .mul (.lit 2147483648) x) := by decide
example : Affine.same (.bin .shl x (.lit 32)) (.lit 0) := by decide
example : Affine.same (.bin .shl x (.lit 4294967295)) (.lit 0) := by decide
example : Affine.same (.bin .shl x y) (.lit 0) = false := by decide

-- Atoms must match exactly. Nonlinear products are never treated as scales.
private def product : Term := .bin .mul x y
example : Affine.same (.bin .sub (.bin .add product x) product) x := by decide
example : Affine.same product x = false := by decide
example : Affine.same (.bin .sub (.bin .add product x) (.bin .mul x x)) x = false :=
  by decide
example : Affine.same (.bin .shl x (.lit 1)) (.bin .shr x (.lit 1)) = false := by decide

-- The expanded size of this shared tree is exponential in its height.
private def double : Nat → Term
  | 0 => .lit 0
  | n + 1 =>
    let a := double n
    .bin .add a a

def limits : IO Unit := do
  unless Affine.same (double 11) (.lit 0) do throw (IO.userError "lost last funded node")
  if Affine.same (double 96) (.lit 0) then throw (IO.userError "unbounded expansion")
  let deep := (List.range 4094).foldl (fun t _ => V.Scalar.Term.unary .neg t) x
  unless Affine.same deep x do throw (IO.userError "failed within the nesting limit")
  if Affine.same (.unary .neg (.unary .neg deep)) x then
    throw (IO.userError "unbounded nesting")

end AffineTests

def main : IO Unit := do
  AffineTests.limits
  IO.println "Affine word comparison checks passed"
