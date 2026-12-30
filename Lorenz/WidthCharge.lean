import Lorenz.Offer

/-!
# Charging a width allowance

Every additional slot adds three steps and three cells to the quote.
Both the peak and the net cell debit increase, so a sequence can spend
the allowance across its parts. Alternative paths share one allowance.
-/
namespace Lorenz.Static.Offer

def quote (p : Offer) (w n : Nat) : Usage :=
  ⟨.ofGate (p.steps.eval n + 3*w) 0,
    ⟨p.cells.peak + 3*w, p.cells.net + (3*w : Nat)⟩, p.frames⟩

@[simp] theorem quote_zero (p : Offer) (n : Nat) : p.quote 0 n = p.atSize n := by
  simp [quote,atSize]

theorem quote_mono {p q : Offer} {a b n : Nat} (h : (p.atSize n).Le (q.atSize n))
    (le : a ≤ b) : (p.quote a n).Le (q.quote b n) := by
  simp only [atSize,quote,Usage.Le,Demand.Le,Demand.ofGate] at h ⊢
  omega

theorem quote_seq (p q : Offer) {a b c : Nat} (n : Nat) (le : a + b ≤ c) :
    ((p.quote a n).seq (q.quote b n)).Le ((p.seq q).quote c n) := by
  refine ⟨?_,?_,.refl _⟩
  · simp only [quote,seq,Usage.seq,Demand.Le,Demand.ofGate,Demand.seq,Loan.Bound.eval_plus]
    omega
  · simp only [quote,seq,Usage.seq,Demand.Le,Demand.seq]
    omega

theorem quote_join (p q : Offer) {a b c : Nat} (n : Nat) (le : max a b ≤ c) :
    ((p.quote a n).join (q.quote b n)).Le ((p.join q).quote c n) := by
  obtain ⟨left,right⟩ := Nat.max_le.mp le
  apply Usage.join_le
  · exact quote_mono (by rw [join_at]; exact Usage.le_join_left ..) left
  · exact quote_mono (by rw [join_at]; exact Usage.le_join_right ..) right

theorem quote_invoke (p : Offer) (a n : Nat) :
    p.invoke.quote a n = (p.quote a n).invoke := by
  simp only [quote,invoke,Usage.invoke,Demand.seq,Demand.ofGate,Loan.Bound.eval_plus,
    Loan.Bound.eval,Usage.mk.injEq,Demand.mk.injEq,and_true]
  omega

theorem quote_times_succ (p : Offer) (k a n : Nat) :
    (p.times (k+1)).quote a n = (p.seq (p.times k)).quote a n := by
  simp only [quote,times,seq,Loan.Bound.eval,Loan.Bound.eval_plus,Demand.times,
    Nat.succ_mul,Nat.add_comm]

theorem quote_times_zero (p : Offer) (n : Nat) : (p.times 0).quote 0 n = .zero := by
  rw [quote_zero,times_at,Usage.times]

end Lorenz.Static.Offer
