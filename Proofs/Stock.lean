import Lorenz.Proof
import Lorenz.Ledger

/-!
# All-or-nothing assembly

The proof uses only the exported Lorenz clauses and generic conservation.
It applies to every conforming provider, including different orders of
acquiring the two parts. The source object supplies the actual signature.
-/
namespace Lorenz.Library.Stock
open Named Static Store Fact

def source := include_str "../examples/stock/stock.lorlib"
def assemble := vproc "assemble" from source
abbrev Inventory := Quota "Boards" × Quota "Chips"

def Outcome (b c : Nat) (result : Sum Inventory Inventory) (paidB paidC : Nat) : Prop :=
  if 1 ≤ b ∧ 2 ≤ c then
    result = .inl (⟨b - 1⟩,⟨c - 2⟩) ∧ paidB = 1 ∧ paidC = 2
  else
    result = .inr (⟨b⟩,⟨c⟩) ∧ paidB = 0 ∧ paidC = 0

private theorem fromClauses (b c : Nat) (result : Sum Inventory Inventory) (paidB paidC : Nat)
    (facts : Satisfies assemble.api.clauses
      ((layout assemble.api.params).measure.view ((⟨b⟩,⟨c⟩),()))
      ((layout assemble.api.results).measure.view (result,())))
    (boards : (layout assemble.api.results).measure.units (result,()) "Boards" + paidB = b)
    (chips : (layout assemble.api.results).measure.units (result,()) "Chips" + paidC = c) :
    Outcome b c result paidB paidC := by
  rw [lorenz_clauses assemble] at facts
  rcases result with ⟨⟨i⟩,⟨j⟩⟩ | ⟨⟨i⟩,⟨j⟩⟩ <;>
    change i + 0 + 0 + paidB = b at boards <;>
    change 0 + j + 0 + paidC = c at chips
  · change Satisfies _ (.pair (.pair (.atom b) (.atom c)) (.atom 0))
      (.pair (.inl (.pair (.atom i) (.atom j))) (.atom 0)) at facts
    simp [Satisfies,Clause.Holds,Guard.Met,Direction.holds,
      Clause.Guarantee,Term.eval,Tree.get,locate] at facts
    unfold Outcome
    split <;> simp <;> omega
  · change Satisfies _ (.pair (.pair (.atom b) (.atom c)) (.atom 0))
      (.pair (.inr (.pair (.atom i) (.atom j))) (.atom 0)) at facts
    simp [Satisfies,Clause.Holds,Guard.Met,Direction.holds,
      Clause.Guarantee,Term.eval,Tree.get,locate] at facts
    unfold Outcome
    split <;> simp <;> omega

theorem atomic (f : assemble.api.Implementation) (b c s : Nat) :
    let x : assemble.api.Input := ((⟨b⟩,⟨c⟩),())
    let es := f.code.history sem observe x s
    Outcome b c (f.code.run sem x s).1.1
      (Ledger.total Ledger.spend "Boards" es) (Ledger.total Ledger.spend "Chips" es) := by
  let x : assemble.api.Input := ((⟨b⟩,⟨c⟩),())
  have facts := f.facts x s
  have chips := f.conserves x s "Chips"
  change _ = 0 + c + 0 at chips
  rw [Nat.zero_add] at chips
  exact fromClauses b c _ _ _ facts (f.conserves x s "Boards") chips

end Lorenz.Library.Stock
