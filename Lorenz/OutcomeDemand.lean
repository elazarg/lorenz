import Lorenz.Residual

/-!
# Funding a continuation chosen by the result of a call

Each alternative pairs a public observation with the demand on that
path. The same observation may occur many times. One grant has to fund
all the listed paths. The path set is fixed independently of that grant.
-/
namespace Lorenz.Demand

variable {α : Type} {xs ys : List (α × Demand)}

/-- The least initial balance when the caller needs `reserve a` after
observing `a`. A list with no possible returns imposes no obligations. -/
def requiredFor (paths : List (α × Demand)) (reserve : α → Nat) : Nat :=
  paths.foldr (fun p tail => max (p.2.required (reserve p.1)) tail) 0

theorem requiredFor_le (reserve : α → Nat) (budget : Nat) :
    requiredFor xs reserve ≤ budget ↔
      ∀ p ∈ xs, p.2.required (reserve p.1) ≤ budget := by
  induction xs with
  | nil => simp [requiredFor]
  | cons p ps ih =>
    change max _ (requiredFor ps reserve) ≤ budget ↔ _
    simp [Nat.max_le, ih]

theorem requiredFor_iff (valid : ∀ p ∈ xs, p.2.Valid) (reserve : α → Nat) (budget : Nat) :
    requiredFor xs reserve ≤ budget ↔
      ∀ p ∈ xs, p.2.peak ≤ budget ∧ reserve p.1 ≤ p.2.remaining budget := by
  simp only [requiredFor_le]
  exact forall_congr' fun p => forall_congr' fun mem => required_iff (valid p mem) _ _

theorem requiredFor_mono {a b : α → Nat} (h : ∀ o, a o ≤ b o) :
    requiredFor xs a ≤ requiredFor xs b := by
  apply (requiredFor_le ..).mpr
  intro p mem
  exact Nat.le_trans (required_mono (.refl _) (h _))
    ((requiredFor_le (xs := xs) b _).mp (Nat.le_refl _) p mem)

/-- A replacement preserves every caller's budget precisely when it
preserves the common peak and every new debit is covered by an old
debit for the same observable result. The witnessing old path need
not have a large enough peak by itself. -/
theorem requiredFor_le_iff (valid : ∀ p ∈ xs, p.2.Valid) :
    (∀ reserve, requiredFor xs reserve ≤ requiredFor ys reserve) ↔
      requiredFor xs (fun _ => 0) ≤ requiredFor ys (fun _ => 0) ∧
      ∀ p ∈ xs, ∃ q ∈ ys, q.1 = p.1 ∧ p.2.net ≤ q.2.net := by
  classical
  constructor
  · intro le
    refine ⟨le _, fun p mem => ?_⟩
    apply Classical.byContradiction
    intro missing
    -- Force this outcome just one unit over the old entry budget.
    let b := requiredFor ys (fun _ => 0)
    let k := fun a => if a = p.1 then ((b : Int) + 1 - p.2.net).toNat else 0
    have old : requiredFor ys k ≤ b := by
      apply (requiredFor_le ..).mpr
      intro q h
      have base : q.2.required 0 ≤ b := (requiredFor_le ..).mp (Nat.le_refl b) q h
      by_cases same : q.1 = p.1
      · have strict : q.2.net < p.2.net := by
          exact Int.lt_of_not_ge fun hle => missing ⟨q, h, same, hle⟩
        simp only [k, same, ite_true, required, seq, ofGate] at base ⊢
        omega
      · simpa [k, same] using base
    have over := (requiredFor_le ..).mp (Nat.le_trans (le k) old) p mem
    simp only [k, ite_true, required, seq, ofGate] at over
    omega
  · rintro ⟨base, cover⟩ k
    apply (requiredFor_le ..).mpr
    intro p mem
    obtain ⟨q, h, same, debit⟩ := cover p mem
    have own := (requiredFor_le ..).mp base p mem
    rw [required_zero (valid p mem)] at own
    have old := (requiredFor_le (xs := ys) k _).mp (Nat.le_refl _) q h
    have mono : requiredFor ys (fun _ => 0) ≤ requiredFor ys k :=
      requiredFor_mono (fun _ => Nat.zero_le _)
    simp only [required, seq, ofGate, same] at old ⊢
    omega

end Lorenz.Demand
