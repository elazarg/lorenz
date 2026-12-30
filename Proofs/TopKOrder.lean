import Proofs.TopKModel

/-!
# Correctness of descending output with repeated readings

Track the multiset still to be emitted. The cap may have been used
several times. Every smaller reading still has its original multiplicity.
-/
namespace Lorenz.Library.TopK
open Scalar

private theorem lower_le (xs : List Word) (c d : Word) :
    lower xs c ≤ d ↔ ∀ x ∈ xs, x < c → x ≤ d := by
  suffices h : ∀ w : Word, xs.foldl (fun z x => if x < c then max z x else z) w ≤ d ↔
      w ≤ d ∧ ∀ x ∈ xs, x < c → x ≤ d by
    rw [lower,h]
    simp [BitVec.le_def]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro w
    rw [List.foldl_cons,ih,List.forall_mem_cons]
    by_cases lt : x < c <;> simp [lt,Std.max_le_iff,and_assoc]

private structure Remaining (xs ys : List Word) (c : Word) (used : Nat) : Prop where
  top : ∀ x ∈ ys, x ≤ c
  count : ys.count c + used = xs.count c
  below : ∀ x, x < c → ys.count x = xs.count x

variable {xs ys : List Word} {c : Word} {used : Nat}

private theorem Remaining.erase (h : Remaining xs ys c used) {d : Word} {prior : Nat}
    (mem : d ∈ ys) (greatest : ∀ x ∈ ys, x ≤ d)
    (count : ys.count d + prior = xs.count d) :
    Remaining xs (ys.erase d) d (prior+1) := by
  refine ⟨fun x hx => greatest x (List.mem_of_mem_erase hx),?_,?_⟩
  · rw [List.count_erase_self]
    have := List.count_pos_iff.mpr mem
    omega
  · intro x lt
    rw [List.count_erase_of_ne (BitVec.ne_of_lt lt)]
    exact h.below x (Std.lt_of_lt_of_le lt (h.top d mem))

/-- After the final copy at the cap, the nonempty remainder consists
exactly of the smaller readings. Its maximum is the next reading, even
when that maximum is zero. -/
private theorem Remaining.step (h : Remaining xs ys c used) (live : ys ≠ []) :
    let next := choose xs c used
    next.1 ∈ ys ∧ Remaining xs (ys.erase next.1) next.1 next.2 := by
  have count := h.count
  rw [choose]
  split
  · have mem : c ∈ ys := List.count_pos_iff.mp (by omega)
    exact ⟨mem,h.erase mem h.top count⟩
  · have gone : c ∉ ys := List.count_eq_zero.mp (by omega)
    have strict (x : Word) (hx : x ∈ ys) : x < c :=
      Std.lt_of_le_of_ne (h.top x hx) (fun eq => gone (eq ▸ hx))
    have same (x : Word) (lt : x < c) : x ∈ ys ↔ x ∈ xs := by
      rw [← List.count_pos_iff,← List.count_pos_iff,h.below x lt]
    obtain ⟨mem,greatest⟩ := (List.max_eq_iff live).mp rfl
    have lt := strict _ mem
    have next : lower xs c = ys.max live := by
      apply BitVec.le_antisymm
      · exact (lower_le ..).mpr fun x hx small => greatest x ((same x small).mpr hx)
      · exact (lower_le ..).mp (BitVec.le_refl _) _ ((same _ lt).mp mem) lt
    rw [next]
    exact ⟨mem,h.erase (prior := 0) mem greatest (h.below _ lt)⟩

private theorem emit_spec (n : Nat) (len : ys.length = n) (h : Remaining xs ys c used) :
    (emit xs n c used).Perm ys ∧ (emit xs n c used).Pairwise (fun x y => y ≤ x) := by
  induction n generalizing ys c used with
  | zero =>
    rw [List.length_eq_zero_iff.mp len,emit]
    exact ⟨.rfl,.nil⟩
  | succ n ih =>
    obtain ⟨mem,rest⟩ := h.step (List.ne_nil_of_length_pos (by omega))
    have shorter : (ys.erase (choose xs c used).1).length = n := by
      rw [List.length_erase_of_mem mem,len]
      rfl
    obtain ⟨perm,sorted⟩ := ih shorter rest
    rw [emit]
    exact ⟨(perm.cons _).trans (List.perm_cons_erase mem).symm,
      List.pairwise_cons.mpr ⟨fun x hx => rest.top x (perm.subset hx),sorted⟩⟩

theorem order_spec (xs : List Word) :
    (order xs).Perm xs ∧ (order xs).Pairwise (fun x y => y ≤ x) := by
  apply emit_spec _ rfl
  exact ⟨fun x _ => BitVec.le_def.mpr (Nat.le_of_lt_succ x.isLt),rfl,fun _ _ => rfl⟩

end Lorenz.Library.TopK
