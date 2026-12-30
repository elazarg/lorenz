import Lorenz.Pricing
import Lorenz.Loan.Compare

/-!
# Shared reservations across a refusal

The first gate must be affordable even when it fails. A refusal that
returns the original input and releases the reservation pays only its
net work before the alternative starts. The two successful continuations
therefore get independent growth allowances at the original input size.
-/
namespace Lorenz.Static
open Store

private def transfer (bill debit : Demand) : Demand := ⟨bill.peak, debit.net⟩

private theorem transfer_le (bill debit yes no : Demand) :
    ((transfer bill debit).seq no).Le ((bill.seq yes).join (debit.seq no)) := by
  simp only [transfer, Demand.Le, Demand.seq, Demand.join]
  omega

private def residual (bill debit : Usage) : Usage :=
  ⟨transfer bill.steps debit.steps, transfer bill.cells debit.cells, transfer bill.frames debit.frames⟩

private theorem residual_le (bill debit yes no : Usage) :
    ((residual bill debit).seq no).Le ((bill.seq yes).join (debit.seq no)) :=
  ⟨transfer_le .., transfer_le .., transfer_le ..⟩

/-- A refund often leaves one plan that always costs less than the
other. Keep the maximum only when the comparison is inconclusive. -/
private def larger (x y : Loan.Bound) : Loan.Bound :=
  if y.fits x then x else if x.fits y then y else x.choice y

private theorem larger_eq (x y : Loan.Bound) (n : Nat) :
    (larger x y).eval n = (x.choice y).eval n := by
  unfold larger
  split
  · rename_i le
    rw [Loan.Bound.eval_choice,Nat.max_eq_left (Loan.Bound.fits_sound le n)]
  split
  · rename_i le
    rw [Loan.Bound.eval_choice,Nat.max_eq_right (Loan.Bound.fits_sound le n)]
  rfl

private def combine (x y : Allowance) : Allowance :=
  let both := x.join y
  { both with plan := { both.plan with steps := larger x.plan.steps y.plan.steps } }

def Allowance.retry (u v w : Allowance) (work : Loan.Bound) : Allowance :=
  combine (u.seq v) { w with plan := (Offer.mk work .zero .zero).seq w.plan }

private theorem paid_join {p q : Allowance} (s n : Nat) :
    ((p.quote s n).join (q.quote s n)).Le ((combine p q).quote s n) := by
  have same : (combine p q).quote s n = (p.join q).quote s n := by
    simp only [Allowance.quote, combine, Allowance.join, Offer.quote, Offer.join, larger_eq]
  rw [same]
  exact Offer.quote_join _ _ n (p.width.eval_join q.width s)

/-- A choice may pay a smaller debit on refusal, provided all inputs
return intact. The proof still requires the dispatch's full peak. -/
theorem PriceBound.retry {α β γ : Type} {i : Account α} {j : Account β} {k : Account γ}
    {x : Prog Op α (Sum β α)} {y : Prog Op β γ} {z : Prog Op α γ}
    {u v w : Allowance} {work : Loan.Bound}
    (h : PriceBound i (sum j i) x u) (l : PriceBound j k y v) (r : PriceBound i k z w)
    (refusal : ∀ a s n b, i.size a ≤ n → (x.run sem a s).1 = .inr b →
      b = a ∧ (x.run sem a s).2.steps.net ≤ (work.eval n : Int) ∧
      (x.run sem a s).2.cells = .zero) :
    PriceBound i k (.seq x (.branch y z)) (u.retry v w work) := by
  let debit := Offer.mk work .zero .zero
  let alt : Allowance := { w with plan := debit.seq w.plan }
  change PriceBound _ _ _ (combine (u.seq v) alt)
  refine ⟨(h.cells.seq l.cells).join (Demand.valid_zero.seq r.cells), ?_, ?_⟩
  · exact Int.max_le.mpr ⟨Int.add_nonpos h.frames l.frames,
      Int.add_nonpos (Int.le_refl _) r.frames⟩
  intro a s n room
  change _ + ((u.seq v).join alt).growAt (i.size a) ≤ n at room
  change Growth _ _ _ _ (((u.seq v).join alt).growAt (i.size a)) ∧ _
  obtain ⟨yes,no⟩ := Nat.max_le.mp ((u.seq v).grow_join alt (i.size a))
  change w.growAt (i.size a) ≤ _ at no
  have base := u.grow_seq v (s := (i.size a)) (Nat.le_refl _)
  obtain ⟨growth, paid⟩ := h.paid a s n (by omega)
  have covered := paid_join (p := u.seq v) (q := alt) (i.size a) n
  simp only [Prog.run,Prog.thenRun]
  cases eq : x.run sem a s with
  | mk out charge =>
    rw [eq] at growth paid
    cases out with
    | inl b =>
      change Growth i j a b _ at growth
      change Covered i j a (b,charge) _ at paid
      obtain ⟨gx,cx⟩ := growth
      have next := u.grow_seq v gx
      obtain ⟨⟨gy,cy⟩,py⟩ := l.paid b (charge.cells.remaining s) n (by omega)
      simp only [Sum.elim_inl]
      refine ⟨⟨by omega,by omega⟩, (paid.seq py).weaken ?_⟩
      exact (Offer.quote_seq _ _ _ (u.width_seq v gx)).trans ((Usage.le_join_left ..).trans covered)
    | inr b =>
      obtain ⟨same,net,unused⟩ := refusal a s n b (by omega) (by rw [eq])
      subst b
      rw [eq] at net unused
      change Covered i i a (a,charge) _ at paid
      have back : Covered i i a (a,charge) (residual (u.quote (i.size a) n) (debit.atSize n)) := by
        refine ⟨⟨paid.1.1,?_⟩,⟨paid.2.1.1,?_⟩,paid.2.2.1,Int.le_trans paid.2.2.2 h.frames⟩
        · change charge.steps.net ≤ _ at net
          change charge.steps.net + (i.phi a : Int) ≤ (i.phi a : Int) + ((work.eval n : Int) - 0)
          omega
        · change charge.cells = .zero at unused
          simp [unused,residual,transfer,debit,Offer.atSize,Demand.zero]
      obtain ⟨⟨gy,cy⟩,py⟩ := r.paid a (charge.cells.remaining s) n (by omega)
      simp only [Sum.elim_inr]
      refine ⟨⟨by omega,by omega⟩, (back.seq py).weaken ?_⟩
      apply Usage.Le.trans (residual_le _ _ (v.quote ((i.size a) + u.growAt (i.size a)) n) _)
      refine (Usage.join_mono (Offer.quote_seq _ _ _ (u.width_seq v (Nat.le_refl _))) ?_).trans covered
      rw [← Offer.quote_zero]
      exact Offer.quote_seq _ _ _ (by change 0 + w.width.eval (i.size a) ≤ w.width.eval (i.size a); omega)

end Lorenz.Static
