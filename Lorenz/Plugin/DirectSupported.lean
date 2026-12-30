import Lorenz.Plugin.DirectCode
import Lorenz.Plugin.Prepare

/-!
# All prepared direct passes satisfy the instruction shape checks

Holding reader lengths below the private cursors rules out aliasing
during zip initialization. Increasing the cursor for an inner scan
preserves that property.
-/
namespace Lorenz.Plugin.DirectBody

private theorem length_ne {i readers cur : Nat}
    (known : i < readers) (above : 4 + readers ≤ cur) : lenSlot i ≠ cur := by
  cases i <;> simp only [lenSlot] <;> omega

theorem safe_of_scoped {b : Code} {readers slots cur : Nat}
    (safe : b.scoped readers slots = true) (above : 4 + readers ≤ cur) :
    safeCursors b cur = true := by
  induction b generalizing cur with
  | skip | stop | set | emit | finish | update => rfl
  | seq _ _ x y =>
    simp only [Code.scoped,safeCursors,Bool.and_eq_true] at safe ⊢
    exact ⟨x safe.1 above,y safe.2 above⟩
  | branch _ _ _ x y | probe _ _ _ _ _ x y =>
    simp only [Code.scoped,safeCursors,Bool.and_eq_true] at safe ⊢
    exact ⟨x safe.1.2 above,y safe.2 above⟩
  | loop t _ ih =>
    simp only [Code.scoped,safeCursors,Bool.and_eq_true] at safe ⊢
    refine ⟨?_,ih safe.2 (by omega)⟩
    cases t with
    | each | merge | times | down => rfl
    | zip =>
      simp only [Traversal.scoped,separate,decide_eq_true_iff] at safe ⊢
      exact ⟨length_ne safe.1.1 above,length_ne safe.1.2.1 above⟩

theorem supported_prepared {e : Entry} (c : Prepared e) :
    supported c.plan.body c.plan.first = true := by
  have high : 4 + c.plan.readers ≤ c.plan.first := by
    have atLeast := c.regs.1
    rw [c.arity] at atLeast
    rw [Plan.first,c.readers]
    omega
  simp [supported,c.closed,safe_of_scoped c.safe high]

end Lorenz.Plugin.DirectBody
