import Lorenz.Owner.Optimize

/-! Tests of the proposal and fallback paths. The equivalence and grant
theorems also cover scripts that the source compiler never generates. -/
open Lorenz Lorenz.Owner Lorenz.Scalar

private def value : Expr := .bin .add (.bin .mul (.var "x") (.var "y")) (.var "z")
private def repeated : Script := .reply [value,value,value,value] []

private def binds : Script → Bool
  | .bind .. => true
  | _ => false

-- Save a repeated value and retain the improvement at the transport boundary.
example : binds repeated.improve := by decide +kernel
example : repeated.improve.work < repeated.work := by decide +kernel

-- Branches may reuse a slot, and their distinct definitions stay local.
private def split : Script :=
  .branch (.var "c") repeated (.reply [] [(.lit 1,value),(.lit 2,value)])
example : (match split.share with
  | .branch _ a b => binds a && binds b
  | _ => false) = true := by decide +kernel

-- A proposed binding with this name would change the final output.
private def collision : Script := .reply [value,value,value,.var "$share0"] []
example : binds collision.share = false := by decide +kernel

private def helper : Helper where
  name := "zero"
  params := []
  inferred := 1
  run := fun _ => (0,1)
  metered := fun _ => Nat.le_refl _
  upper := 0
  bounded := fun _ => Nat.le_refl _

-- Neither an opaque helper call nor an existing binding gets rewritten.
private def external : Script := .reply [value,value,value,.call helper .nil] []
example : binds external.share = false := by decide +kernel
example : (match (Script.bind "x" (.lit 1) repeated).share with
  | .bind _ _ tail => binds tail
  | _ => true) = false := by decide +kernel

def main : IO Unit := pure ()
