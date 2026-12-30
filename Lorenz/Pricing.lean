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
  simp only [costOf, Allowance.growAt, Allowance.quote, Width.eval_zero, Nat.add_zero,
    Offer.quote_zero] at room ⊢
  exact ⟨(h.estimate a s n (by omega)).1, (h.covered a s n room).weaken (offer_sound x n)⟩

theorem declare (h : PriceBound i j x u) {b : Named.Bill} (le : u.Le b.allowance) :
    PriceBound i j x b.allowance := by
  refine ⟨Int.le_refl _, Int.le_refl _, fun a s n room => ?_⟩
  have g := le.grow (i.size a)
  obtain ⟨⟨size,cap⟩,paid⟩ := h.paid a s n (by omega)
  exact ⟨⟨by omega, by omega⟩, paid.weaken (le.quote _ _)⟩

theorem seq (h : PriceBound i j x u) (t : PriceBound j k y v) :
    PriceBound i k (.seq x y) (u.seq v) := by
  refine ⟨h.cells.seq t.cells, Int.add_nonpos h.frames t.frames, fun a s n room => ?_⟩
  have base := u.grow_seq v (s := i.size a) (Nat.le_refl _)
  obtain ⟨⟨gx,cx⟩, px⟩ := h.paid a s n (by omega)
  have next := u.grow_seq v gx
  obtain ⟨⟨gy,cy⟩, py⟩ := t.paid (x.run sem a s).1 ((x.run sem a s).2.cells.remaining s) n (by omega)
  simp only [Prog.run,Prog.thenRun]
  exact ⟨⟨by omega,by omega⟩, (px.seq py).weaken (Offer.quote_seq _ _ _ (u.width_seq v gx))⟩

theorem first (h : PriceBound i j x u) :
    PriceBound (pair i k) (pair j k) (.first x) u := by
  refine ⟨h.cells, h.frames, fun a s n room => ?_⟩
  have smaller : i.size a.1 ≤ (pair i k).size a := Nat.le_add_right ..
  have g := u.grow_mono smaller
  obtain ⟨⟨size,cap⟩, paid⟩ := h.paid a.1 s n (by omega)
  refine ⟨?_,(paid.first k a.2).weaken (u.quote_mono smaller)⟩
  simp only [Growth, Prog.run, pair] at *
  omega

theorem join {p : Prog Op α γ} (h : PriceBound i k p u) (t : PriceBound j k y v) :
    PriceBound (sum i j) k (.branch p y) (u.join v) := by
  refine ⟨h.cells.join t.cells, Int.max_le.mpr ⟨h.frames, t.frames⟩, ?_⟩
  rintro (a|b) s n room
  · simp only [sum, Sum.elim_inl] at room
    have g := u.grow_join v (i.size a)
    obtain ⟨⟨size,cap⟩, paid⟩ := h.paid a s n (by omega)
    refine ⟨?_, paid.weaken ((Usage.le_join_left ..).trans
      (Offer.quote_join _ _ n (u.width.eval_join v.width (i.size a))))⟩
    simp only [Growth, sum, Sum.elim_inl, Prog.run]; omega
  · simp only [sum, Sum.elim_inr] at room
    have g := u.grow_join v (j.size b)
    obtain ⟨⟨size,cap⟩, paid⟩ := t.paid b s n (by omega)
    refine ⟨?_, paid.weaken ((Usage.le_join_right ..).trans
      (Offer.quote_join _ _ n (u.width.eval_join v.width (j.size b))))⟩
    simp only [Growth, sum, Sum.elim_inr, Prog.run]; omega

theorem times (h : PriceBound i i z u) (visits : Nat) :
    PriceBound i i (.loop visits z) (u.times visits) := by
  refine ⟨h.cells.times visits, ?_, fun a s n room => ?_⟩
  · change (u.plan.frames.times visits).net ≤ 0
    induction visits with
    | zero => exact Int.le_refl _
    | succ _ ih => exact Int.add_nonpos h.frames ih
  simp only [Prog.run]
  induction visits generalizing a s with
  | zero =>
    simp only [Allowance.quote, Allowance.times, Width.times_zero, Width.eval_zero, Offer.quote_times_zero]
    exact ⟨by simp [Growth, Prog.iter], .refl .., .refl .., .refl _⟩
  | succ count ih =>
    have base := u.grow_times count (s := i.size a) (Nat.le_refl _)
    obtain ⟨⟨grow,cap⟩, pay⟩ := h.paid a s n (by omega)
    have next := u.grow_times count grow
    obtain ⟨⟨rest,back⟩, paid⟩ := ih (z.run sem a s).1 ((z.run sem a s).2.cells.remaining s) (by omega)
    simp only [Prog.iter, Prog.thenRun]
    refine ⟨⟨by omega, by omega⟩,(pay.seq paid).weaken ?_⟩
    simp only [Allowance.quote, Allowance.times, Offer.quote_times_succ, Width.times_succ]
    exact Offer.quote_seq _ _ n (u.width_seq (u.times count) grow)

theorem invoke (h : PriceBound i j x u) : PriceBound i j (.call x) u.invoke := by
  refine ⟨h.cells, h.frames, fun a s n room => ?_⟩
  obtain ⟨grow, paid⟩ := h.paid a s n room
  simp only [Allowance.quote, Allowance.invoke, Offer.quote_invoke, Prog.run]
  exact ⟨grow, paid.invoke⟩

end PriceBound

theorem PriceBound.closed {p : Prog Op Unit Unit} (h : PriceBound unitSize unitSize p u)
    (s : Nat) : (p.run sem () s).2.Le (u.quote 0 (u.growAt 0)) := by
  simpa [Covered, Funded, unitSize, Usage.Le, Demand.Le] using
    (h.paid () s (u.growAt 0) (by simp [unitSize])).2

end Lorenz.Static
