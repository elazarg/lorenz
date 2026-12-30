import Proofs.TopKModel

/-!
# Selecting by a binary cutoff

The lower endpoint has at least k readings at or above it. At most
k - 1 readings reach the exclusive upper endpoint. Taking that endpoint
in the naturals allows the initial interval to end at 2^32.
-/
namespace Lorenz.Library.TopK
open Scalar

private def atLeast (xs : List Word) (n : Nat) :=
  xs.countP (fun x => decide (n ≤ x.toNat))

private theorem above_nat (xs : List Word) (t : Word) :
    above xs t = atLeast xs t.toNat := by
  simp [above, atLeast, BitVec.le_def]

private theorem better_length (xs : List Word) (c : Word) :
    (better xs c).length = atLeast xs (c.toNat + 1) := by
  simp only [better, ← List.countP_eq_length_filter, atLeast, BitVec.lt_def, Nat.succ_le_iff]

/-- When n bits remain, the chosen prefix is aligned to a block of 2^n
values. The next untested bit marks the midpoint of this block. -/
private theorem search_bounds (xs : List Word) (k n : Nat) (lo bit : Word)
    (aligned : 2^n ∣ lo.toNat) (mask : bit.toNat = 2^n / 2)
    (low : k ≤ above xs lo) (high : atLeast xs (lo.toNat + 2^n) ≤ k - 1) :
    let c := (search xs k n (lo,bit)).1
    k ≤ above xs c ∧ (better xs c).length ≤ k - 1 := by
  induction n generalizing lo bit with
  | zero => exact ⟨low, by rw [better_length]; exact high⟩
  | succ n ih =>
    have half : bit.toNat = 2^n := by simpa [Nat.pow_succ] using mask
    have shifted : (bit >>> 1).toNat = 2^n / 2 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, half]
    have mid : (lo ||| bit).toNat = lo.toNat + 2^n := by
      obtain ⟨a,ha⟩ := aligned
      rw [BitVec.toNat_or, half, ha]
      have lt : 2^n < 2^(n+1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n)
      exact (Nat.two_pow_add_eq_or_of_lt lt a).symm
    have left := Nat.pow_dvd_of_le_of_pow_dvd (Nat.le_succ n) aligned
    simp only [search, probe]
    split
    · rename_i ok
      refine ih _ _ ?_ shifted ok ?_
      · rw [mid]
        exact Nat.dvd_add left (Nat.dvd_refl _)
      · rw [mid, Nat.add_assoc, ← Nat.mul_two, ← Nat.pow_succ]
        exact high
    · rename_i no
      refine ih _ _ left shifted low ?_
      rw [← mid, ← above_nat]
      omega

/-- Saturating subtraction also covers the empty selection. -/
theorem cutoff_bounds (xs : List Word) (k : Nat) (le : k ≤ xs.length) :
    k ≤ above xs (cutoff xs k) ∧ (better xs (cutoff xs k)).length ≤ k - 1 := by
  refine search_bounds xs k 32 0 0x80000000 (Nat.dvd_zero _) (by decide) ?_ ?_
  · simpa [above, BitVec.le_def] using le
  · have empty : atLeast xs (0 + 2^32) = 0 := by
      apply List.countP_eq_zero.mpr
      intro x _
      exact fun h => Nat.not_le_of_lt x.isLt (of_decide_eq_true h)
    exact Nat.le_trans (Nat.le_of_eq empty) (Nat.zero_le _)

theorem cutoff_bracket (xs : List Word) (k : Nat) (pos : 0 < k) (le : k ≤ xs.length) :
    (better xs (cutoff xs k)).length < k ∧ k ≤ above xs (cutoff xs k) := by
  obtain ⟨low,high⟩ := cutoff_bounds xs k le
  exact ⟨by omega, low⟩

private theorem above_anti (xs : List Word) {t c : Word} (h : t ≤ c) :
    above xs c ≤ above xs t := by
  apply List.countP_mono_left
  intro x _ hi
  simp only [decide_eq_true_eq, BitVec.le_def] at h hi ⊢
  exact Nat.le_trans h hi

/-- For a positive request the cutoff is the greatest threshold at
which at least k readings qualify. -/
theorem cutoff_iff (xs : List Word) (k : Nat) (pos : 0 < k) (le : k ≤ xs.length) (t : Word) :
    k ≤ above xs t ↔ t ≤ cutoff xs k := by
  obtain ⟨strict, enough⟩ := cutoff_bracket xs k pos le
  refine ⟨fun ok => ?_, fun h => Nat.le_trans enough (above_anti xs h)⟩
  by_cases higher : t ≤ cutoff xs k
  · exact higher
  apply False.elim
  apply Nat.not_le_of_lt strict
  refine Nat.le_trans ok ?_
  rw [better, ← List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro x _ hi
  simp only [decide_eq_true_eq, BitVec.le_def, BitVec.lt_def] at higher hi ⊢
  omega

theorem better_le (xs : List Word) (k : Nat) (le : k ≤ xs.length) :
    (better xs (cutoff xs k)).length ≤ k :=
  Nat.le_trans (cutoff_bounds xs k le).2 (Nat.sub_le _ _)

/-- Samples strictly above the cutoff are retained with their full
multiplicity. Every other selected position is a copy of the cutoff. -/
theorem select_spec (xs : List Word) (k : Nat) (le : k ≤ xs.length) :
    (select xs k).length = k ∧ ∀ t : Word, above (select xs k) t = min k (above xs t) := by
  have size : (select xs k).length = k := by
    have := better_le xs k le
    simp only [select, List.length_append, List.length_replicate]
    omega
  refine ⟨size, ?_⟩
  intro t
  by_cases h : t ≤ cutoff xs k
  · have many := Nat.le_trans (cutoff_bounds xs k le).1 (above_anti xs h)
    rw [Nat.min_eq_left many]
    refine Eq.trans ?_ size
    apply List.countP_eq_length.mpr
    intro x mem
    simp [select, better, BitVec.lt_def, BitVec.le_def] at mem h ⊢
    rcases mem with ⟨_,gt⟩ | ⟨_,rfl⟩ <;> omega
  · have same : above (select xs k) t = above xs t := by
      simp only [select, above, better, List.countP_append, List.countP_replicate,
        List.countP_filter, decide_eq_true_eq, h, ite_false, Nat.add_zero]
      congr 1
      funext x
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.lt_def] at h ⊢
      omega
    have small : above (select xs k) t ≤ (select xs k).length := List.countP_le_length
    omega

end Lorenz.Library.TopK
