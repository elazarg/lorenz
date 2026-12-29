import Lorenz.Resource

/-!
# What a continuation needs

A demand acts on a required exit balance. Its action and the remaining
balance after a funded run answer opposite directions of the same
question. The action characterizes the full order on valid demands.
-/

namespace Lorenz.Demand

variable {x y : Demand}

/-- The smallest entry balance that pays `x` and leaves `reserve`. -/
def required (x : Demand) (reserve : Nat) : Nat :=
  (x.seq (.ofGate reserve 0)).peak

theorem required_iff (ok : x.Valid) (reserve budget : Nat) :
    x.required reserve ≤ budget ↔ x.peak ≤ budget ∧ reserve ≤ x.remaining budget :=
  seq_fits ok (.ofGate reserve 0) budget

theorem required_le_iff (ok : x.Valid) (reserve budget : Nat) :
    x.required reserve ≤ budget ↔ x.Le (.ofGate budget reserve) := by
  rw [required_iff ok]
  simp only [Valid, remaining, Le, ofGate] at *
  omega

/-- The floor calculated backwards is exact for a forward replay,
even when a gate pays out more than it asks for. -/
theorem replay_required (gates : List (Nat × Nat)) (reserve budget : Nat) :
    (summarize gates).required reserve ≤ budget ↔
      ∃ left, replay gates budget = some left ∧ reserve ≤ left := by
  rw [required_iff (summarize_valid gates),replay_eq]
  split <;> simp_all <;> omega

theorem required_seq (x y : Demand) (reserve : Nat) :
    (x.seq y).required reserve = x.required (y.required reserve) :=
  by unfold required; rw [seq_assoc]; rfl

theorem required_join (x y : Demand) (reserve : Nat) :
    (x.join y).required reserve = max (x.required reserve) (y.required reserve) := by
  simp only [required,seq,join,ofGate]
  omega

@[simp] theorem required_zero (ok : x.Valid) : x.required 0 = x.peak :=
  congrArg peak (seq_zero ok)

theorem required_mono (h : x.Le y) {a b : Nat} (le : a ≤ b) :
    x.required a ≤ y.required b :=
  (seq_mono h (show (ofGate a 0).Le (ofGate b 0) by simp only [Le,ofGate]; omega)).1

/-- One boundary test characterizes pointwise improvement. At the
old minimum, also require all the credit the old run would leave. -/
theorem le_iff_boundary (hx : x.Valid) (hy : y.Valid) :
    x.Le y ↔ x.required (y.remaining y.peak) ≤ y.peak := by
  rw [required_iff hx]
  constructor
  · exact fun h => ⟨h.1,h.remaining _⟩
  · rintro ⟨peak,rest⟩
    have old := balance hy (Nat.le_refl _)
    have new := balance hx peak
    exact ⟨peak,by omega⟩

/-- This order is exact over all possible future demands. The reverse
direction needs just a single continuation gate. -/
theorem le_iff_required (hx : x.Valid) (hy : y.Valid) :
    x.Le y ↔ ∀ reserve, x.required reserve ≤ y.required reserve := by
  refine ⟨fun h _ => required_mono h (Nat.le_refl _),fun h => ?_⟩
  apply (le_iff_boundary hx hy).mpr
  exact Nat.le_trans (h _) ((le_iff_boundary hy hy).mp (.refl _))

theorem le_iff_continuations (hx : x.Valid) (hy : y.Valid) :
    x.Le y ↔ ∀ k : Demand, (x.seq k).peak ≤ (y.seq k).peak := by
  exact ⟨fun h k => (seq_mono h (.refl k)).1,
    fun h => (le_iff_required hx hy).mpr fun reserve => h (.ofGate reserve 0)⟩

end Lorenz.Demand
