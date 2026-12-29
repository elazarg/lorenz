import Lorenz.Check
import Lorenz.Replace

/-! Public, size-indexed resource ceilings for owning procedures. -/
namespace Lorenz.Named
open Static Store

/-- The public price includes the full advertised allowance at each
nested call. A replacement never has to match a private discount. -/
def Bill.cached {i : Account α} {j : Account β} (p : Block i j) : Bill :=
  ⟨p.portable.growth, p.portable.plan.invoke⟩

/-- An isolated call may retain its whole input allowance for steps
and storage. Its frame is always returned. -/
def Bill.demand (b : Bill) (n : Nat) : Usage :=
  let limit := b.budget n
  ⟨.ofGate limit.steps 0, .ofGate limit.cells 0, ⟨limit.frames, 0⟩⟩

theorem Signature.Implementation.isolated {b : Signature} (f : b.Implementation)
    (n : Nat) (x : b.Input) (s : Nat) (size : (layout b.params).measure.size x ≤ n) :
    let r := f.code.run sem x s
    r.2.Le (b.bill.demand n) ∧
    (layout b.results).measure.size r.1 ≤ (layout b.params).measure.size x + b.bill.growth := by
  let cap := n + b.bill.growth
  obtain ⟨grow, estimate⟩ := f.priced.paid x s cap (Nat.add_le_add size (Nat.le_refl _))
  have stock := (layout b.params).phi_le x
  refine ⟨?_, grow.1⟩
  simp only [Covered, Funded, Offer.atSize, Demand.ofGate, Demand.Le, Bill.allowance] at estimate
  simp only [Usage.Le, Bill.demand, Bill.budget, Demand.Le, Demand.ofGate, cap] at *
  omega

def Bill.describe (b : Bill) : String :=
  s!"steps<=s+({b.offer.steps}) cells<=2*s+{b.offer.cells.peak} " ++
  s!"frames<={b.offer.frames.peak} n=s+{b.growth}"

def Bill.covers (a b : Bill) : Bool :=
  decide (a.growth ≤ b.growth ∧ a.offer.cells.peak ≤ b.offer.cells.peak ∧
    a.offer.frames.peak ≤ b.offer.frames.peak) &&
  a.offer.steps.fits b.offer.steps

theorem Bill.refines {a b : Bill} (ok : a.covers b = true) :
    a.allowance.Le b.allowance := by
  simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨g,c,f⟩, prices⟩ := ok
  have price := Loan.Bound.fits_sound prices
  refine ⟨g, fun n => ?_⟩
  have := price n
  simp only [allowance, Offer.atSize, Usage.Le, Demand.Le, Demand.ofGate]
  omega

theorem Bill.dispatch {i : Account α} {j : Account β} (p : Block i j) {b : Bill}
    (env : Providers) (ok : (Bill.cached p).covers b = true) :
    PriceBound i j (.call (p.link env)) b.allowance := by
  have h := (p.priced env).invoke
  apply h.declare
  refine Allowance.Le.trans ?_ (Bill.refines ok)
  refine ⟨Nat.le_refl _, fun n => ?_⟩
  exact ⟨.refl _, ⟨Nat.le_refl _, h.cells⟩, ⟨Nat.le_refl _, h.frames⟩⟩

theorem Bill.covers_sound {a b : Bill} (ok : a.covers b = true) (n : Nat) :
    a.growth ≤ b.growth ∧ (a.budget n).steps ≤ (b.budget n).steps ∧
    (a.budget n).cells ≤ (b.budget n).cells ∧ (a.budget n).frames ≤ (b.budget n).frames := by
  have h := Bill.refines ok
  have g := h.1
  have c := (h.2 0).2.1.1
  have f := (h.2 0).2.2.1
  have price : ∀ m, a.offer.steps.eval m ≤ b.offer.steps.eval m := fun m => (h.2 m).1.1
  have steps := Nat.le_trans (price (n+a.growth)) (b.offer.steps.mono (Nat.add_le_add_left g n))
  exact ⟨g, Nat.add_le_add_left steps n, Nat.add_le_add_left c (2*n), f⟩

theorem Bill.refl (b : Bill) : b.covers b = true := by
  simp [covers, Loan.Bound.fits]

open Scalar.Parse (Parser pop accept expect amount)

def Bill.parse : Parser (Option Bill) := do
  unless ← accept "budget" do return none
  expect "steps"
  expect "s"
  expect "+"
  let steps ← Loan.Elab.ceiling
  expect "cells"
  expect "2"
  expect "*"
  expect "s"
  expect "+"
  let cells ← amount
  expect "frames"
  let frames ← amount
  expect "growth"
  let growth ← amount
  return some ⟨growth,steps,⟨cells,0⟩,⟨frames,0⟩⟩

end Lorenz.Named
