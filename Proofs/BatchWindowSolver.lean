import Lorenz.Proof
import Lorenz.Proof.Natural
import Proofs.BatchWindowBytes
import Proofs.BatchWindowRun

/-! The scalar helper is a solver for the full family of report sizes.
Its own grant is separate from the owner's grant that it computes. -/
namespace Lorenz.Library.Batch.Window
open Scalar

def limits : Nat → Nat
  | 0 => 2560
  | 1 => 4096
  | 2 | 3 => 2^32-1
  | _ => 0

def params (b d f s : Nat) : Nat → Nat
  | 0 => b
  | 1 => d
  | 2 => f
  | 3 => s
  | _ => 0

private def calcCells (d k f s : Nat) :=
  let j := min k ((f - min f (2*d+12)) / 24)
  let next := d+3*(j+1)
  let cap := next+1+max next (2*d)
  let cells := if k ≤ j then s else min s cap
  if k = 0 then
    if d+12 ≤ f then (if d+2 ≤ s then s else 0) else 0
  else if 2*d+15*k+11 ≤ f then
    if d+3*k+2 ≤ cells then cells else 0
  else 0

private theorem visible : ∀ b d f s : Nat,
    (formula.val.naturalPrice limits,(formula.val.natural (params b d f s)).value) =
      (true,calcCells d (count b d) f s) := by kernel_rfl

theorem no_wrap : formula.val.naturalPrice limits := by
  have h := visible 0 0 0 0
  simp only [Prod.mk.injEq] at h
  exact h.1

private theorem grant (d k f s : Nat) : calcCells d k f s = choose d k f s := by
  have debit : f - min f (2*d+12) = f - (2*d+12) := by omega
  simp only [calcCells,choose,debit]
  by_cases empty : k = 0
  · simp only [ite_eq_left empty]
    by_cases affordable : d+12 ≤ f <;> simp [affordable]
  simp only [ite_eq_right empty]
  by_cases paid : 2*d+15*k+11 ≤ f
  · rw [ite_eq_left paid,ite_eq_right (Nat.not_lt_of_ge paid)]
    by_cases full : k ≤ (f - (2*d+12))/24
    · rw [Nat.min_eq_left full]
      simp only [ite_eq_left full,ite_eq_left (Nat.le_refl _)]
    · have short := Nat.lt_of_not_ge full
      rw [Nat.min_eq_right (Nat.le_of_lt short)]
      simp only [ite_eq_right full]
      have capEq (i : Nat) : capacity d (i+1) - 1 =
          d+3*(i+1)+1+max (d+3*(i+1)) (2*d) := by
        simp only [capacity,BatchAppend.live,BatchAppend.grow,ite_eq_right (show 3*(i+1) ≠ 0 by omega)]
        omega
      rw [capEq]
  · rw [ite_eq_right paid,ite_eq_left (Nat.lt_of_not_ge paid)]

def args (b d f s : Nat) : List Word :=
  [BitVec.ofNat 32 b, BitVec.ofNat 32 d, BitVec.ofNat 32 f, BitVec.ofNat 32 s]

variable (b d f s : Nat) (wire : b ≤ 2560) (audit : d ≤ 4096) (fuel : f < 2^32) (space : s < 2^32)
include wire audit fuel space

private theorem bounded (i : Nat) : params b d f s i ≤ limits i ∧ limits i < 2^32 := by
  match i with
  | 0 => exact ⟨wire,by decide⟩
  | 1 => exact ⟨audit,by decide⟩
  | 2 | 3 | _+4 => simp only [params,limits]; omega

theorem source_value : (price.run (args b d f s)).1.toNat = choose d (count b d) f s := by
  have small := bounded b d f s wire audit fuel space
  have input : (fun i => (values (args b d f s) i).toNat) = params b d f s := by
    funext i
    have atIndex : values (args b d f s) i = BitVec.ofNat 32 (params b d f s i) := by
      match i with
      | 0 | 1 | 2 | 3 | _+4 => rfl
    rw [atIndex,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (small i).1 (small i).2)]
  have bound : ∀ i, (values (args b d f s) i).toNat ≤ limits i := fun i =>
    Nat.le_trans (Nat.le_of_eq (congrFun input i)) (small i).1
  rw [formula.property,Term.natural_eq bound no_wrap,input]
  have h := visible b d f s
  simp only [Prod.mk.injEq] at h
  exact h.2.trans (grant ..)

theorem checked :
    let xs := args b d f s
    ∃ w left, Wasm.execute bytes (values xs) cap = some (w,left) ∧
      price.within xs 82 = some (w,(price.run xs).2) ∧
      w.toNat = choose d (count b d) f s := by
  obtain ⟨w,left,exec,_,_,_,_,result⟩ :=
    certificate.run (values (args b d f s)) cap (by rw [bill]; exact Wasm.Bill.refl _)
  refine ⟨w,left,exec,?_,?_⟩
  · have paid := Nat.le_trans (price.paid (args b d f s)) (Nat.le_of_eq cost)
    rw [← result (args b d f s) rfl,price.within_spec,Scalar.limit,ite_eq_left paid]
  · rw [← result (args b d f s) rfl]
    exact source_value b d f s wire audit fuel space

end Lorenz.Library.Batch.Window
