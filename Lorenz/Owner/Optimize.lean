import Lorenz.Owner.Share
import Lorenz.Owner.Emit
import Lorenz.Offers

/-!
# Use transport prices to check a proposed rewrite

Expression sharing may change the structural step price of a script.
Keep a rewrite only if every previously funded transport stays funded.
-/
namespace Lorenz.Owner.Script

def improve (p : Script) : Script :=
  let q := p.share
  if q.work ≤ p.work ∧ q.width ≤ p.width then q else p

theorem improve_ok (p : Script) (v : Scalar.Env) :
    p.improve.eval v = p.eval v := by
  dsimp only [improve]
  split <;> simp [share_ok]

theorem improve_offer (p : Script) (ps : List String) (limit : Nat) (xs args : List Scalar.Word) :
    (p.improve.entry ps limit).offer [xs] args = (p.entry ps limit).offer [xs] args := by
  rw [offer,offer,improve_ok]

theorem improve_quote (p : Script) (ps : List String) (limit n : Nat) :
    ((p.entry ps limit).quote [n]).Covers ((p.improve.entry ps limit).quote [n]) := by
  rw [quote,quote]
  dsimp only [improve]
  split <;> simp only [Budget.Covers] <;> omega

theorem improve_admitted (p : Script) (ps : List String) (limit n : Nat) (b : Budget)
    (funded : (p.entry ps limit).admitted [n] b) :
    (p.improve.entry ps limit).admitted [n] b := by
  rw [admitted] at funded ⊢
  dsimp only [improve]
  split <;> omega

end Lorenz.Owner.Script
