import Proofs.TopKSelect
import Proofs.TopKOrder

/-!
# The selected output is the descending prefix

In a descending list, a reading at position i reaches a threshold
exactly when more than i readings reach it. This includes ties.
-/
namespace Lorenz.Library.TopK
open Scalar

private theorem at_rank {xs : List Word} (sorted : xs.Pairwise (fun x y => y ≤ x))
    {i : Nat} (hi : i < xs.length) (t : Word) :
    t ≤ xs[i] ↔ i < above xs t := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    obtain ⟨top,tail⟩ := List.pairwise_cons.mp sorted
    by_cases hit : t ≤ x
    · have step : above (x :: xs) t = above xs t + 1 := by
        simp [above, hit]
      cases i with
      | zero => simp [step, hit]
      | succ i =>
        rw [List.getElem_cons_succ, step, Nat.succ_lt_succ_iff]
        exact ih tail (Nat.lt_of_succ_lt_succ hi)
    · have miss (z : Word) (hz : z ∈ x :: xs) : ¬ t ≤ z := by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hit
        · exact fun h => hit (BitVec.le_trans h (top z hz))
      have empty : above (x :: xs) t = 0 :=
        List.countP_eq_zero.mpr fun z hz h => miss z hz (of_decide_eq_true h)
      simp [empty, miss _ (List.getElem_mem hi)]

private theorem descending (xs : List Word) :
    (xs.mergeSort (fun x y => decide (y ≤ x))).Pairwise (fun x y => y ≤ x) := by
  have sorted := List.pairwise_mergeSort (le := fun x y : Word => decide (y ≤ x))
    (fun _ _ _ a b => decide_eq_true (BitVec.le_trans (of_decide_eq_true b) (of_decide_eq_true a)))
    (fun x y => by simpa using BitVec.le_total y x) xs
  simpa only [decide_eq_true_eq] using sorted

private theorem above_perm {xs ys : List Word} (h : xs.Perm ys) (t : Word) :
    above xs t = above ys t := h.countP_eq _

theorem result_eq (xs : List Word) (k : Nat) :
    result xs k = (xs.mergeSort (fun x y => decide (y ≤ x))).take k := by
  obtain ⟨size,counts⟩ := select_spec xs (min k xs.length) (Nat.min_le_right ..)
  obtain ⟨perm,sorted⟩ := order_spec (select xs (min k xs.length))
  let ys := xs.mergeSort (fun x y => decide (y ≤ x))
  have length : (result xs k).length = min k xs.length := perm.length_eq.trans size
  apply List.ext_getElem
  · rw [length, List.length_take, List.length_mergeSort]
  intro i hi hj
  have inside : i < min k xs.length := length ▸ hi
  have index : i < ys.length := by
    rw [List.length_take] at hj
    exact Nat.lt_of_lt_of_le hj (Nat.min_le_right ..)
  have same (t : Word) : t ≤ (result xs k)[i] ↔ t ≤ ys[i] := by
    unfold result
    rw [at_rank sorted hi, at_rank (descending xs) index, above_perm perm, counts,
      above_perm (List.mergeSort_perm ..)]
    omega
  rw [List.getElem_take]
  exact BitVec.le_antisymm ((same _).mp (BitVec.le_refl _)) ((same _).mpr (BitVec.le_refl _))

end Lorenz.Library.TopK
