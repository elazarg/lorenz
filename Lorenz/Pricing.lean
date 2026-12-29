import Lorenz.AmortizedCheck
import Lorenz.Conservation

/-!
# Compositional prices at an ownership boundary

The raw offer is one way to obtain a bound. Retaining the inequality for
actual executions lets us also use conservation. In particular a loop
can recover all temporary storage on *each* visit, even when taking
independent maxima over its branches obscures that fact.
-/
namespace Lorenz.Static
open Store

variable {α β γ : Type} {i : Account α} {j : Account β} {k : Account γ}
  {x : Prog Op α β} {y : Prog Op β γ} {z : Prog Op α α} {u v : Allowance}

namespace PriceBound

theorem ofShape (h : Shape i j x) : PriceBound i j x (costOf x) := by
  refine ⟨(offer_net x).1, (offer_net x).2, fun a s n room => ?_⟩
  simp only [costOf] at room
  exact ⟨(h.estimate a s n (by omega)).1, (h.covered a s n room).weaken (offer_sound x n)⟩

theorem declare (h : PriceBound i j x u) {b : Named.Bill} (le : u.Le b.allowance) :
    PriceBound i j x b.allowance := by
  refine ⟨Int.le_refl _, Int.le_refl _, fun a s n room => ?_⟩
  have grow := Nat.add_le_add_left le.1 (i.size a)
  obtain ⟨⟨size,cap⟩,paid⟩ := h.paid a s n (Nat.le_trans grow room)
  have := le.1
  exact ⟨⟨Nat.le_trans size grow, by omega⟩, paid.weaken (le.2 n)⟩

theorem seq (h : PriceBound i j x u) (t : PriceBound j k y v) :
    PriceBound i k (.seq x y) (u.seq v) := by
  refine ⟨h.cells.seq t.cells, ?_, fun a s n room => ?_⟩
  · exact Int.add_nonpos h.frames t.frames
  simp only [Growth, Allowance.seq, Offer.seq_at, Prog.run, Prog.thenRun] at *
  obtain ⟨⟨gx,cx⟩, px⟩ := h.paid a s n (by omega)
  obtain ⟨⟨gy,cy⟩, py⟩ := t.paid (x.run sem a s).1 ((x.run sem a s).2.cells.remaining s) n (by omega)
  exact ⟨by omega, px.seq py⟩

theorem first (h : PriceBound i j x u) :
    PriceBound (pair i k) (pair j k) (.first x) u := by
  refine ⟨h.cells, h.frames, fun a s n room => ?_⟩
  simp only [Growth, Prog.run, pair] at *
  obtain ⟨⟨size,cap⟩, paid⟩ := h.paid a.1 s n (by omega)
  exact ⟨by omega, paid.first k a.2⟩

theorem join {p : Prog Op α γ} (h : PriceBound i k p u) (t : PriceBound j k y v) :
    PriceBound (sum i j) k (.branch p y) (u.join v) := by
  refine ⟨h.cells.join t.cells, Int.max_le.mpr ⟨h.frames, t.frames⟩, ?_⟩
  rintro (a|b) s n room
  · simp only [Growth, Allowance.join, Offer.join_at, sum, Sum.elim_inl, Prog.run] at *
    obtain ⟨⟨size,cap⟩, paid⟩ := h.paid a s n (by omega)
    exact ⟨by omega, paid.weaken (Usage.le_join_left ..)⟩
  · simp only [Growth, Allowance.join, Offer.join_at, sum, Sum.elim_inr, Prog.run] at *
    obtain ⟨⟨size,cap⟩, paid⟩ := t.paid b s n (by omega)
    exact ⟨by omega, paid.weaken (Usage.le_join_right ..)⟩

theorem times (h : PriceBound i i z u) (visits : Nat) :
    PriceBound i i (.loop visits z) (u.times visits) := by
  refine ⟨h.cells.times visits, ?_, fun a s n room => ?_⟩
  · change (u.plan.frames.times visits).net ≤ 0
    induction visits with
    | zero => exact Int.le_refl _
    | succ _ ih => exact Int.add_nonpos h.frames ih
  simp only [Growth, Allowance.times, Offer.times_at, Prog.run] at *
  induction visits generalizing a s with
  | zero => exact ⟨by simp [Prog.iter], .refl .., .refl .., .refl _⟩
  | succ count ih =>
    rw [Nat.succ_mul] at room
    obtain ⟨⟨grow,cap⟩, pay⟩ := h.paid a s n (by omega)
    obtain ⟨⟨rest,back⟩, paid⟩ := ih (z.run sem a s).1 ((z.run sem a s).2.cells.remaining s) (by omega)
    simp only [Prog.iter, Prog.thenRun, Nat.succ_mul, Usage.times]
    exact ⟨by omega, pay.seq paid⟩

theorem invoke (h : PriceBound i j x u) : PriceBound i j (.call x) u.invoke := by
  refine ⟨h.cells, h.frames, fun a s n room => ?_⟩
  obtain ⟨grow, paid⟩ := h.paid a s n room
  simp only [Allowance.invoke, Offer.invoke_at, Prog.run]
  exact ⟨grow, paid.invoke⟩

end PriceBound

theorem PriceBound.closed {p : Prog Op Unit Unit} (h : PriceBound unitSize unitSize p u)
    (s : Nat) : (p.run sem () s).2.Le (u.plan.atSize u.growth) := by
  simpa [Covered, Funded, unitSize, Usage.Le, Demand.Le] using
    (h.paid () s u.growth (by simp [unitSize])).2

end Lorenz.Static
