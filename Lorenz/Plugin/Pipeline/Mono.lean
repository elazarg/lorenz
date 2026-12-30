import Lorenz.Plugin.Pipeline.Entry

/-! Raising the length of the first reader can only increase the
published cost and width of the current pass and its successors. -/
namespace Lorenz.Stream

/-- Raising only the intermediate length is safe for uniform bills
and for polynomials in individual reader lengths. -/
theorem amount_cons_mono (bill : Loan.Bound) (detail : Option Rates) (ns : List Nat)
    {m n : Nat} (h : m ≤ n) :
    amount bill detail (m :: ns) ≤ amount bill detail (n :: ns) := by
  cases detail with
  | none =>
    exact bill.mono (Nat.max_le.mpr ⟨Nat.le_trans h (Nat.le_max_left ..), Nat.le_max_right ..⟩)
  | some rates =>
    unfold amount Rates.atLengths
    apply Rates.eval_mono
    intro i
    cases i with
    | zero => exact h
    | succ => exact Nat.le_refl _

theorem Func.costAt_cons_mono (f : Func) (ns : List Nat) {m n : Nat} (h : m ≤ n) :
    f.costAt (m :: ns) ≤ f.costAt (n :: ns) :=
  amount_cons_mono f.work.bill f.stepRates ns h

theorem Func.widthAt_cons_mono (f : Func) (ns : List Nat) {m n : Nat} (h : m ≤ n) :
    f.widthAt (m :: ns) ≤ f.widthAt (n :: ns) :=
  amount_cons_mono f.output.bill f.widthRates ns h

end Lorenz.Stream

namespace Lorenz.Plugin.Pipeline

/-- The first pass always consumes reader zero, leaving the same remaining
readers for its successor. Only the intermediate width can increase. -/
theorem amounts_mono (c : Pipeline) (ns : List Nat) {m n : Nat} (h : m ≤ n) :
    (c.amounts (m :: ns)).1 ≤ (c.amounts (n :: ns)).1 ∧
    (c.amounts (m :: ns)).2.Le (c.amounts (n :: ns)).2 := by
  induction c generalizing ns m n with
  | last e =>
    exact ⟨e.provider.costAt_cons_mono ns h, Scratch.single_mono (e.provider.widthAt_cons_mono ns h)⟩
  | more e t ih =>
    obtain ⟨k,eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt e.positive)
    simp only [amounts,eq,List.take_succ_cons,List.drop_succ_cons]
    have width := e.provider.widthAt_cons_mono (ns.take k) h
    have rest := ih (ns.drop k) width
    exact ⟨Nat.add_le_add (e.provider.costAt_cons_mono _ h) rest.1,
      Scratch.prepend_mono width rest.2⟩

end Lorenz.Plugin.Pipeline
