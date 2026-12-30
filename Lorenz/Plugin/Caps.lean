import Lorenz.Plugin.Input
import Lorenz.Stream.Sound

/-!
# Per-reader reservations

An empty cap list retains the uniform layout. Otherwise every reader
has its own ceiling, and its region starts just after the sum of all
earlier ceilings. All offsets and sizes here are measured in words.
-/
namespace Lorenz.Plugin
namespace Caps

private def fits : List Nat → List Nat → Bool
  | [], [] => true
  | c :: cs, n :: ns => decide (n ≤ c) && fits cs ns
  | _, _ => false

def allows (cs ns : List Nat) : Bool := if cs = [] then true else fits cs ns

def base (cs : List Nat) (limit r : Nat) : Nat :=
  if cs = [] then r * limit else (cs.take r).sum

def maxCost (f : Stream.Func) (cs : List Nat) (limit : Nat) : Nat :=
  if cs = [] then f.cost limit else f.costAt cs

def maxWidth (f : Stream.Func) (cs : List Nat) (limit : Nat) : Nat :=
  if cs = [] then f.width limit else f.widthAt cs

@[simp] theorem allows_nil (ns : List Nat) : allows [] ns = true := rfl
@[simp] theorem base_zero (cs : List Nat) (limit : Nat) : base cs limit 0 = 0 := by
  simp [base]

@[simp] theorem base_nil (limit r : Nat) : base [] limit r = r * limit := rfl

end Caps

abbrev Within (ns : List Nat) (limit : Nat) (cs : List Nat) : Prop :=
  span ns ≤ limit ∧ Caps.allows cs ns = true

namespace Caps
variable {cs ns : List Nat} {limit : Nat}

theorem within_mono {n m : Nat} (a : Within ns n cs) (b : n ≤ m) : Within ns m cs :=
  ⟨Nat.le_trans a.1 b, a.2⟩

private theorem fits_iff :
    fits cs ns = true ↔ ns.length = cs.length ∧ ∀ i : Nat, ns[i]?.getD 0 ≤ cs[i]?.getD 0 := by
  induction cs generalizing ns with
  | nil => cases ns <;> simp [fits]
  | cons c cs ih =>
    cases ns with
    | nil => simp [fits]
    | cons n ns =>
      simp only [fits, Bool.and_eq_true, decide_eq_true_eq, ih, List.length_cons, Nat.succ.injEq]
      constructor
      · rintro ⟨head, count, tail⟩
        exact ⟨count, fun | 0 => head | i+1 => tail i⟩
      · rintro ⟨count, le⟩
        exact ⟨le 0, count, fun i => le (i+1)⟩

theorem allows_iff (present : cs ≠ []) :
    allows cs ns = true ↔ ns.length = cs.length ∧ ∀ i : Nat, ns[i]?.getD 0 ≤ cs[i]?.getD 0 := by
  rw [allows, ite_eq_right present, fits_iff]

private theorem amount_le (bill : Loan.Bound) (detail : Option Stream.Rates)
    (le : ∀ i : Nat, ns[i]?.getD 0 ≤ cs[i]?.getD 0) :
    Stream.amount bill detail ns ≤ Stream.amount bill detail cs := by
  cases detail with
  | none =>
    apply bill.mono
    apply span_le.mpr
    rw [List.forall_mem_iff_forall_getElem]
    intro i hi
    have bound := le i
    rw [List.getElem?_eq_getElem hi] at bound
    apply Nat.le_trans bound
    by_cases valid : i < cs.length
    · rw [List.getElem?_eq_getElem valid]
      exact span_mem (List.getElem_mem valid)
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt valid)]
      exact Nat.zero_le _
  | some rates => exact Stream.Rates.eval_mono rates le

theorem cost_le (f : Stream.Func) (h : Within ns limit cs) : f.costAt ns ≤ maxCost f cs limit := by
  unfold maxCost
  split
  · exact f.costAt_le ns (span_le.mp h.1)
  · exact amount_le _ _ ((allows_iff ‹cs ≠ []›).mp h.2).2

theorem width_le (f : Stream.Func) (h : Within ns limit cs) : f.widthAt ns ≤ maxWidth f cs limit := by
  unfold maxWidth
  split
  · exact f.widthAt_le ns (span_le.mp h.1)
  · exact amount_le _ _ ((allows_iff ‹cs ≠ []›).mp h.2).2

theorem get_le (h : Within ns limit cs) (i : Nat) : ns[i]?.getD 0 ≤ cs[i]?.getD limit := by
  by_cases empty : cs = []
  · subst cs
    by_cases hi : i < ns.length
    · rw [List.getElem?_eq_getElem hi]
      exact span_le.mp h.1 _ (List.getElem_mem hi)
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt hi)]
      exact Nat.zero_le _
  · apply Nat.le_trans (((allows_iff empty).mp h.2).2 i)
    cases cs[i]? <;> simp

theorem base_mono (cs : List Nat) (limit : Nat) {i j : Nat} (le : i ≤ j) :
    base cs limit i ≤ base cs limit j := by
  unfold base
  split
  · exact Nat.mul_le_mul_right _ le
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [List.take_add, List.sum_append]
    exact Nat.le_add_right ..

theorem step_le (h : Within ns limit cs) {i : Nat} (hi : i < ns.length) :
    base cs limit i + ns[i]?.getD 0 ≤ base cs limit (i+1) := by
  have bound := get_le h i
  unfold base
  split
  · subst cs
    rw [Nat.succ_mul]
    exact Nat.add_le_add_left bound _
  · have valid : i < cs.length := (((allows_iff ‹cs ≠ []›).mp h.2).1 ▸ hi)
    rw [List.take_succ_eq_append_getElem valid, List.sum_append, List.sum_singleton]
    rw [List.getElem?_eq_getElem valid] at bound
    exact Nat.add_le_add_left bound _

theorem end_le (h : Within ns limit cs) {i : Nat} (hi : i < ns.length) :
    base cs limit i + ns[i]?.getD 0 ≤ base cs limit ns.length :=
  Nat.le_trans (step_le h hi) (base_mono _ _ hi)

theorem sum_le (h : Within ns limit cs) : ns.sum ≤ base cs limit ns.length := by
  suffices ∀ i ≤ ns.length, (ns.take i).sum ≤ base cs limit i by
    simpa using this ns.length (Nat.le_refl _)
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    have bound := step_le h hi
    rw [List.getElem?_eq_getElem hi] at bound
    rw [List.take_succ_eq_append_getElem hi, List.sum_append, List.sum_singleton]
    exact Nat.le_trans (Nat.add_le_add_right (ih (Nat.le_of_lt hi)) _) bound

end Caps
end Lorenz.Plugin
