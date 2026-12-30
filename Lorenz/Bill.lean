import Lorenz.Check
import Lorenz.Replace

/-! Public, size-indexed resource ceilings for owning procedures. -/
namespace Lorenz.Named
open Static Store

/-- The public price includes the full advertised allowance at each
nested call. A replacement never has to match a private discount. -/
def Bill.cached {i : Account α} {j : Account β} (p : Block i j) : Bill :=
  ⟨p.portable.growth, p.portable.plan.invoke, [], p.portable.width⟩

/-- An isolated call may retain its whole input allowance for steps
and storage. Its frame is always returned. -/
def Bill.demand (b : Bill) (n : Nat) : Usage :=
  let limit := b.budget n
  ⟨.ofGate limit.steps 0, .ofGate limit.cells 0, ⟨limit.frames, 0⟩⟩

theorem Signature.Implementation.isolated {b : Signature} (f : b.Implementation)
    (n : Nat) (x : b.Input) (s : Nat) (size : (layout b.params).measure.size x ≤ n) :
    let r := f.code.run sem x s
    r.2.Le (b.bill.demand n) ∧
    (layout b.results).measure.size r.1 ≤ (layout b.params).measure.size x + b.bill.growAt n := by
  let cap := n + b.bill.growAt n
  have mono := b.bill.allowance.grow_mono size
  obtain ⟨grow, paid⟩ := f.priced.paid x s cap (Nat.add_le_add size mono)
  have estimate := paid.weaken (b.bill.allowance.quote_mono size)
  have stock := (layout b.params).phi_le x
  refine ⟨?_, Nat.le_trans grow.1 (Nat.add_le_add_left mono _)⟩
  simp only [Covered, Funded, Allowance.quote, Offer.quote, Demand.ofGate, Demand.Le, Bill.allowance] at estimate
  simp only [Usage.Le, Bill.demand, Bill.budget, Demand.Le, Demand.ofGate, cap] at *
  omega

def Bill.describe (b : Bill) : String :=
  let dynamic := b.width.cap != 0
  let price := if dynamic then "+3*w" else ""
  let size := if dynamic then
    s!"+w w=min({b.width.cap},{b.width.rate}*s+{b.width.offset})" else ""
  s!"steps<=s+({b.offer.steps}){price} cells<=2*s+{b.offer.cells.peak}{price} " ++
  s!"frames<={b.offer.frames.peak} n=s+{b.growth}{size}" ++
  String.join (b.debits.map fun d => s!" {d.describe}")

def Bill.spaceFits (a b : Bill) : Bool :=
  decide (a.growth ≤ b.growth ∧ a.width.Le b.width ∧ a.offer.cells.peak ≤ b.offer.cells.peak ∧
    a.offer.frames.peak ≤ b.offer.frames.peak)

def Bill.covers (a b : Bill) : Bool :=
  a.spaceFits b && a.offer.steps.fits b.offer.steps && Debit.covers a.debits b.debits

theorem Bill.refines {a b : Bill} (ok : a.covers b = true) :
    a.allowance.Le b.allowance := by
  simp only [covers, spaceFits, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨g,w,c,f⟩, prices⟩,_⟩ := ok
  have price := Loan.Bound.fits_sound prices
  refine ⟨g,w, fun n => ?_⟩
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
  simp [check, cached, spaceFits, StepAnalysis.verify, Loan.Bound.fits, Width.Le.refl]

theorem Bill.checked {i : Account α} {j : Account β} (p : Block i j) {b : Bill}
    (env : Providers) (ok : b.check p = true) (a : α) (s n : Nat)
    (room : i.size a + b.growAt (i.size a) ≤ n) :
    let r := (Prog.call (p.link env)).run sem a s
    (Growth i j a r.1 (b.growAt (i.size a)) ∧ Covered i j a r (b.allowance.quote (i.size a) n)) ∧
    Debit.Paid b.debits (j.view r.1) (i.phi a) (j.phi r.1) r.2.steps := by
  obtain ⟨space,proof⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨g,w,c,f⟩ := of_decide_eq_true space
  have width := w.eval (i.size a)
  have more : p.portable.growAt (i.size a) ≤ b.growAt (i.size a) :=
    Nat.add_le_add g width
  have enough := Nat.le_trans (Nat.add_le_add_left more _) room
  have old := (p.priced env).invoke
  obtain ⟨⟨grow,cap⟩,steps,cells,frame⟩ := old.paid a s n enough
  let extra := 3*b.width.eval (i.size a)
  have usual (fits : (Bill.cached p).offer.steps.fits b.offer.steps = true) :=
    steps.weaken (v := Demand.ofGate (b.offer.steps.eval n + extra) 0) (by
      have le := Loan.Bound.fits_sound fits n
      simp only [cached, Allowance.quote, Allowance.invoke, Offer.quote, Demand.Le,
        Demand.ofGate, extra] at width le ⊢
      omega)
  obtain ⟨price,terms⟩ := p.stepAnalysis.call.verify_sound proof env a s n extra enough usual
  refine ⟨⟨⟨Nat.le_trans grow (Nat.add_le_add_left more _), ?_⟩,price,
    cells.weaken ?_, frame.trans ⟨f,old.frames⟩⟩,terms⟩
  · change _ ≤ _ + _ + 2*p.portable.growAt (i.size a) at cap
    omega
  · have valid := old.cells
    simp only [Demand.Le, Demand.Valid, Bill.allowance, Allowance.quote, Offer.quote,
      Allowance.invoke, Offer.invoke, cached] at c width valid ⊢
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
    a.growAt n ≤ b.growAt n ∧ (a.budget n).steps ≤ (b.budget n).steps ∧
    (a.budget n).cells ≤ (b.budget n).cells ∧ (a.budget n).frames ≤ (b.budget n).frames := by
  have h := Bill.refines ok
  have g : a.growAt n ≤ b.growAt n := h.grow n
  have w : a.width.eval n ≤ b.width.eval n := h.2.1.eval n
  have c : a.offer.cells.peak ≤ b.offer.cells.peak := (h.2.2 0).2.1.1
  have f : a.offer.frames.peak ≤ b.offer.frames.peak := (h.2.2 0).2.2.1
  have price : ∀ m, a.offer.steps.eval m ≤ b.offer.steps.eval m := fun m => (h.2.2 m).1.1
  have steps := Nat.le_trans (price (n+a.growAt n)) (b.offer.steps.mono (Nat.add_le_add_left g n))
  simp only [budget]
  omega

theorem Bill.monotone (b : Bill) {x y : Nat} (le : x ≤ y) :
    (b.budget x).steps ≤ (b.budget y).steps ∧ (b.budget x).cells ≤ (b.budget y).cells ∧
    (b.budget x).frames ≤ (b.budget y).frames := by
  have extra := Nat.mul_le_mul_left 3 (b.width.mono le)
  have sizes : x + b.growAt x ≤ y + b.growAt y := Nat.add_le_add le (b.allowance.grow_mono le)
  exact ⟨Nat.add_le_add (Nat.add_le_add le (b.offer.steps.mono sizes)) extra,
    Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 le) _) extra,Nat.le_refl _⟩

theorem Bill.refl (b : Bill) : b.covers b = true := by
  simp [covers, spaceFits, Loan.Bound.fits, Debit.covers_refl, Width.Le.refl]

open Scalar.Parse (Parser accept expect amount)

/-- Inspect the entire prefix so ordinary prices such as 3*n still
reach the polynomial parser unchanged. -/
private def widthCharge : Parser Bool := do
  if let "3" :: "*" :: "w" :: rest ← get then
    set rest
    expect "+"
    return true
  return false

private def readGrowth (charged : Bool) : Parser (Nat × Width) := do
  let variableWidth ← accept "w"
  unless variableWidth == charged do
    throw "use 'growth w' together with '3*w +' in both steps and cells"
  unless variableWidth do
    let fixed ← amount
    if ← accept "where" then throw "a width declaration requires 'growth w'"
    return (fixed,.zero)
  let fixed ← if ← accept "+" then amount else pure 0
  expect "where"
  expect "w"
  expect "="
  expect "min"
  expect "("
  let cap ← amount
  expect ","
  let rate ← if ← accept "s" then pure 1 else do
    let r ← amount
    expect "*"
    expect "s"
    pure r
  let offset ← if ← accept "+" then amount else pure 0
  expect ")"
  return (fixed,.clamp cap rate offset)

def Bill.parse : Parser (Option Bill) := do
  unless ← accept "budget" do return none
  expect "steps"
  expect "s"
  expect "+"
  let charged ← widthCharge
  let steps ← Loan.Elab.ceiling
  expect "cells"
  expect "2"
  expect "*"
  expect "s"
  expect "+"
  unless charged == (← widthCharge) do
    throw "include '3*w +' in both steps and cells"
  let cells ← amount
  expect "frames"
  let frames ← amount
  expect "growth"
  let (growth,width) ← readGrowth charged
  return some ⟨growth,⟨steps,⟨cells,0⟩,⟨frames,0⟩⟩,[],width⟩

end Lorenz.Named
