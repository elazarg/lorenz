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

namespace Lorenz.Plugin
open Scalar

theorem Entry.handoffWidth_mono (e : Entry) (args : List Word)
    {xs ys : List Nat} (h : e.provider.widthAt xs ≤ e.provider.widthAt ys) :
    e.handoffWidth xs args ≤ e.handoffWidth ys args := by
  unfold handoffWidth
  split
  · exact h
  · dsimp only
    omega

namespace Pipeline

/-- The first pass always consumes reader zero, leaving the same remaining
readers for its successor. Only the intermediate width can increase. -/
theorem amounts_mono (c : Pipeline) (ns : List Nat) (args : List Word) {m n : Nat} (h : m ≤ n) :
    (c.amounts (m :: ns) args).1 ≤ (c.amounts (n :: ns) args).1 ∧
    (c.amounts (m :: ns) args).2.Le (c.amounts (n :: ns) args).2 := by
  induction c generalizing ns args m n with
  | last e =>
    exact ⟨e.provider.costAt_cons_mono ns h, Scratch.single_mono (e.handoffWidth_mono args (e.provider.widthAt_cons_mono ns h))⟩
  | more e t ih =>
    obtain ⟨k,eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt e.positive)
    simp only [amounts,eq,List.take_succ_cons,List.drop_succ_cons]
    have width := e.handoffWidth_mono args (e.provider.widthAt_cons_mono (ns.take k) h)
    have rest := ih (ns.drop k) (args.drop e.provider.params.length) width
    exact ⟨Nat.add_le_add (Nat.add_le_add (e.provider.costAt_cons_mono _ h) rest.1)
        (e.transferSteps_mono width),
      Scratch.prepend_mono width rest.2⟩

/-- Supplying the request words can refine the width or leave it
unchanged. A length-only reservation therefore funds all word values. -/
theorem amounts_universal (c : Pipeline) (ns : List Nat) (args : List Word) :
    (c.amounts ns args).1 ≤ (c.amounts ns []).1 ∧
    (c.amounts ns args).2.Le (c.amounts ns []).2 := by
  induction c generalizing ns args with
  | last e =>
    simp only [amounts, e.handoffWidth_empty]
    exact ⟨Nat.le_refl _,Scratch.single_mono (e.handoffWidth_le ns args)⟩
  | more e t ih =>
    let left := ns.take e.provider.readers.length
    let right := ns.drop e.provider.readers.length
    have width := e.handoffWidth_le left args
    have tail := ih (e.handoffWidth left args :: right) (args.drop e.provider.params.length)
    have mono := t.amounts_mono right [] width
    simp only [amounts, List.drop_nil, e.handoffWidth_empty]
    exact ⟨Nat.add_le_add (Nat.add_le_add_left (Nat.le_trans tail.1 mono.1) _)
        (e.transferSteps_mono width),
      Scratch.prepend_mono width (tail.2.trans mono.2)⟩

theorem admitted_universal (c : Pipeline) (ns : List Nat) (b : Budget)
    (funded : c.admitted ns [] b = true) (args : List Word) :
    c.admitted ns args b = true := by
  obtain ⟨len,time,space,frame⟩ := (c.admitted_iff ..).mp funded
  obtain ⟨steps,_,peak⟩ := c.amounts_universal ns args
  exact (c.admitted_iff ..).mpr ⟨len,Nat.le_trans (Nat.add_le_add_right steps _) time,
    Nat.le_trans (Nat.add_le_add_left peak _) space,frame⟩

end Pipeline
end Lorenz.Plugin
