import Lorenz.ScalarExpr

/-! The stream keeps loan registers separate from its work counter and caller. -/
namespace Lorenz.Loan.Measured
open Scalar

def slot (key : String) := "$loan." ++ key
def tally := "$cost"
def fetch (v : Env) : Env := fun key => v (slot key)

@[simp] theorem slot_inj (x y : String) : slot x = slot y ↔ x = y := by
  simp [slot]

@[simp] theorem slot_ne_tally (x : String) : slot x ≠ tally := by
  intro eq
  have h := congrArg String.toList eq
  simp [slot, tally] at h

@[simp] theorem tally_ne_slot (x : String) : tally ≠ slot x := Ne.symm (slot_ne_tally x)

@[simp] theorem fetch_put (v : Env) (key : String) (x : Word) :
    fetch (put v (slot key) x) = put (fetch v) key x := by
  funext k
  simp [fetch, put]

@[simp] theorem fetch_tally (v : Env) (x : Word) :
    fetch (put v tally x) = fetch v := by
  funext k
  simp [fetch, put]

end Lorenz.Loan.Measured
