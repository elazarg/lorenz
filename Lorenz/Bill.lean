import Lorenz.Check
import Lorenz.Replace

/-! Public, size-indexed resource ceilings for owning procedures. -/
namespace Lorenz.Named
open Static Store

/-- The public price includes the full advertised allowance at each
nested call. A replacement never has to match a private discount. -/
def Bill.cached {i : Account α} {j : Account β} (p : Block i j) : Bill :=
  ⟨p.portable.growth, p.portable.plan.invoke, []⟩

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
  s!"frames<={b.offer.frames.peak} n=s+{b.growth}" ++
  String.join (b.debits.map fun d => s!" {d.describe}")

def Bill.spaceFits (a b : Bill) : Bool :=
  decide (a.growth ≤ b.growth ∧ a.offer.cells.peak ≤ b.offer.cells.peak ∧
    a.offer.frames.peak ≤ b.offer.frames.peak)

def Bill.covers (a b : Bill) : Bool :=
  a.spaceFits b && a.offer.steps.fits b.offer.steps && Debit.covers a.debits b.debits

theorem Bill.refines {a b : Bill} (ok : a.covers b = true) :
    a.allowance.Le b.allowance := by
  simp only [covers, spaceFits, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨g,c,f⟩, prices⟩,_⟩ := ok
  have price := Loan.Bound.fits_sound prices
  refine ⟨g, fun n => ?_⟩
  have := price n
  simp only [allowance, Offer.atSize, Usage.Le, Demand.Le, Demand.ofGate]
  omega

/-- A client may exploit a refund through the path analysis when the
aggregate step bill alone cannot establish its declared price. -/
def Bill.check {i : Account α} {j : Account β} (b : Bill) (p : Block i j) : Bool :=
  let coarse := Bill.cached p
  coarse.spaceFits b &&
    p.stepAnalysis.call.verify (coarse.offer.steps.fits b.offer.steps) b.offer.steps b.debits

theorem Bill.check_cached {i : Account α} {j : Account β} (p : Block i j) :
    (Bill.cached p).check p = true := by
  simp [check, cached, spaceFits, StepAnalysis.verify, Loan.Bound.fits]

theorem Bill.checked {i : Account α} {j : Account β} (p : Block i j) {b : Bill}
    (env : Providers) (ok : b.check p = true) (a : α) (s n : Nat)
    (room : i.size a + b.growth ≤ n) :
    let r := (Prog.call (p.link env)).run sem a s
    (Growth i j a r.1 b.growth ∧ Covered i j a r (b.allowance.plan.atSize n)) ∧
    Debit.Paid b.debits (j.view r.1) (i.phi a) (j.phi r.1) r.2.steps := by
  obtain ⟨space,proof⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨g,c,f⟩ := of_decide_eq_true space
  have enough : i.size a + p.portable.growth ≤ n :=
    Nat.le_trans (Nat.add_le_add_left g _) room
  have old := (p.priced env).invoke
  obtain ⟨⟨grow,cap⟩,steps,cells,frame⟩ := old.paid a s n enough
  have usual (fits : (Bill.cached p).offer.steps.fits b.offer.steps = true) :=
    steps.weaken (v := Demand.ofGate (b.offer.steps.eval n) 0)
      ⟨Loan.Bound.fits_sound fits n, by
        have le := Loan.Bound.fits_sound fits n
        change (Demand.ofGate ((Bill.cached p).offer.steps.eval n) 0).net ≤ _
        simp [Demand.ofGate,le]⟩
  obtain ⟨price,terms⟩ := p.stepAnalysis.call.verify_sound proof env a s n enough usual
  refine ⟨⟨⟨Nat.le_trans grow (Nat.add_le_add_left g _),?_⟩,price,
    cells.weaken ⟨c,Int.le_trans old.cells (Int.ofNat_le.mpr c)⟩,
    frame.trans ⟨f,old.frames⟩⟩,terms⟩
  change p.portable.growth ≤ b.growth at g
  change _ ≤ _ + _ + 2*p.portable.growth at cap
  omega

theorem Bill.dispatch {i : Account α} {j : Account β} (p : Block i j) {b : Bill}
    (env : Providers) (ok : b.check p = true) :
    PriceBound i j (.call (p.link env)) b.allowance :=
  ⟨Int.le_refl _, Int.le_refl _, fun a s n room => (Bill.checked p env ok a s n room).1⟩

theorem Bill.debited {i : Account α} {j : Account β} (p : Block i j) {b : Bill}
    (env : Providers) (ok : b.check p = true) (a : α) (s : Nat) :
    let r := (Prog.call (p.link env)).run sem a s
    Debit.Paid b.debits (j.view r.1) (i.phi a) (j.phi r.1) r.2.steps :=
  (Bill.checked p env ok a s _ (Nat.le_refl _)).2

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
  simp [covers, spaceFits, Loan.Bound.fits, Debit.covers_refl]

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
  return some ⟨growth,⟨steps,⟨cells,0⟩,⟨frames,0⟩⟩,[]⟩

end Lorenz.Named
