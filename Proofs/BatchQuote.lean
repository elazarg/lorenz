import Proofs.BatchQuotePlan

/-!
# Executable batch reservations before the first guest runs

The caller knows only the selected provider, wire size and old audit
length. Each query asks one pure word helper for a component. The
helper's bill is paid separately from the work it quotes.
-/
namespace Lorenz.Library.Batch.Quote
open Scalar WithPolicy

def args (c : Choice) (b d axis : Nat) : List Word :=
  [BitVec.ofNat 32 (key c), BitVec.ofNat 32 b, BitVec.ofNat 32 d, BitVec.ofNat 32 axis]

variable (c : Choice) (b d : Nat)

private theorem bounded (axis : Nat) (wire : b ≤ 13104) (audit : d ≤ 4096)
    (valid : axis < 8) (i : Nat) : params c b d axis i ≤ limits i ∧ limits i < 2^32 := by
  match i with
  | 0 => simp only [params,limits]; cases c <;> decide
  | 1 => exact ⟨wire,by decide⟩
  | 2 => exact ⟨audit,by decide⟩
  | 3 => exact ⟨Nat.le_of_lt_succ valid,by decide⟩
  | _+4 => simp [limits,params]

theorem source_value (axis : Nat) (wire : b ≤ 13104) (audit : d ≤ 4096)
    (valid : axis < 8) :
    (price.run (args c b d axis)).1.toNat = field (c.account b d) axis := by
  have small := bounded c b d axis wire audit valid
  have input : (fun i => (values (args c b d axis) i).toNat) = params c b d axis := by
    funext i
    have atIndex : values (args c b d axis) i = BitVec.ofNat 32 (params c b d axis i) := by
      match i with
      | 0 | 1 | 2 | 3 | _+4 => rfl
    rw [atIndex,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (small i).1 (small i).2)]
  have bound : ∀ i, (values (args c b d axis) i).toNat ≤ limits i := fun i =>
    Nat.le_trans (Nat.le_of_eq (congrFun input i)) (small i).1
  rw [formula.property,Term.natural_eq bound no_wrap,input]
  exact account c b d axis wire valid

theorem checked (axis : Nat) (wire : b ≤ 13104) (audit : d ≤ 4096) (valid : axis < 8) :
    let xs := args c b d axis
    ∃ w left, Wasm.execute bytes (values xs) cap = some (w,left) ∧
      price.within xs 156 = some (w,(price.run xs).2) ∧
      w.toNat = field (c.account b d) axis := by
  obtain ⟨w,left,exec,_,_,_,_,result⟩ :=
    certificate.run (values (args c b d axis)) cap (by rw [bill]; exact Wasm.Bill.refl _)
  refine ⟨w,left,exec,?_,?_⟩
  · have paid := Nat.le_trans (price.paid (args c b d axis)) (Nat.le_of_eq cost)
    rw [← result (args c b d axis) rfl,price.within_spec,Scalar.limit,ite_eq_left paid]
  · rw [← result (args c b d axis) rfl]
    exact source_value c b d axis wire audit valid

def invoke (axis : Nat) : Option Nat :=
  (Wasm.execute bytes (values (args c b d axis)) cap).map (·.1.toNat)

def reserve : Option Account := do
  let source := (⟨← invoke c b d 0, ← invoke c b d 1, ← invoke c b d 2⟩ : Budget)
  let owner := (⟨← invoke c b d 3, ← invoke c b d 4, ← invoke c b d 5⟩ : Budget)
  return ⟨source,owner,← invoke c b d 6,← invoke c b d 7⟩

theorem exact_reserve (wire : b ≤ 13104) (audit : d ≤ 4096) :
    reserve c b d = some (c.account b d) := by
  have eq (axis : Nat) (valid : axis < 8) : invoke c b d axis = some (field (c.account b d) axis) := by
    obtain ⟨w,left,exec,_,v⟩ := checked c b d axis wire audit valid
    rw [invoke,exec,Option.map_some]
    exact congrArg some v
  simp only [reserve,eq 0 (by decide),eq 1 (by decide),eq 2 (by decide),eq 3 (by decide),
    eq 4 (by decide),eq 5 (by decide),eq 6 (by decide),eq 7 (by decide)]
  rfl

end Lorenz.Library.Batch.Quote
