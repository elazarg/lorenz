import Lorenz.Offers
import Proofs.Frequencies

/-!
# Admission among certified frequency implementations

The choice is made before data validation. A feasible grant admits
an implementation. A valid query and a credit are still needed to publish.
-/
namespace Lorenz.Library.Frequencies

def offers (n q : Nat) : List Budget :=
  if n ≤ 8064 ∧ q ≤ 128 then [indexedPrice n q, scanPrice n q] else []

theorem admits (n q : Nat) (b : Budget) :
    b.Funds (offers n q) ↔
      indexed.admitted [n,q] b = true ∨ scan.admitted [n,q] b = true := by
  rw [indexed_admitted,scan_admitted]
  unfold offers
  split <;> rename_i limits <;> simp [Budget.Funds,Budget.Covers,Funded,limits]

end Lorenz.Library.Frequencies
