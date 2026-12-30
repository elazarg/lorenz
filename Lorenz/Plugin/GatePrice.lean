import Lorenz.Plugin.Prefix

/-!
# Exact prices for gates with straight-line price expressions

Each possible exit has a fixed instruction count and fixed peaks when
the price expressions themselves have no branches. The source request
alone determines the exit. `GateCode.admission` also applies to gates
with branching price expressions, using the actual path meter.
-/
namespace Lorenz
namespace Wasm

theorem Expr.spent_of_flat (e : Expr) (w : Env) (flat : e.cost.control = 0) :
    e.spent w = e.cost := by
  induction e with
  | const | get => rfl
  | eqz x ih =>
    simp only [Expr.spent,Expr.cost,ih flat]
  | bin _ x y hx hy =>
    simp only [Expr.cost, Cost.binary] at flat
    simp only [Expr.spent,Expr.cost,hx (by omega),hy (by omega)]
  | select x y c hx hy hc =>
    simp only [Expr.cost, Cost.select] at flat
    simp only [Expr.spent,Expr.cost,hx (by omega),hy (by omega),hc (by omega)]
  | branch =>
    simp only [Expr.cost,Cost.branch] at flat
    omega

end Wasm
namespace Plugin.GateCode
open Wasm

structure Schedule where
  lengths : Cost
  steps : Cost
  cells : Cost
  frames : Cost
  admitted : Cost
  deriving Repr, DecidableEq

def schedule (p : Plan) : Schedule :=
  let l := Memory.inputTest p
  let s := appendCost l (Memory.priceTest p.steps.cost)
  let c := appendCost s (Memory.priceTest p.cells.cost)
  let f := appendCost c Memory.wordTest
  ⟨appendCost l Memory.ret, appendCost s Memory.ret, appendCost c Memory.ret,
    appendCost f Memory.ret, f⟩

def Schedule.forRequest (s : Schedule) (e : Entry) (ns : List Nat) (b : Budget) : Cost :=
  if ¬ Within ns e.limit e.caps then s.lengths
  else if b.steps < (e.quote ns).steps then s.steps
  else if b.cells < (e.quote ns).cells then s.cells
  else if b.frames = 0 then s.frames
  else s.admitted

private theorem noSaves (a : Cost) : appendCost a ⟨0,0,0⟩ = a := by
  simp [appendCost]

theorem paid {e : Entry} (c : Prepared e)
    (flat : c.plan.steps.cost.control = 0 ∧ c.plan.cells.cost.control = 0)
    (ns : List Nat) (args : List Word) (steps cells frames calls : Word)
    (len : span ns < 2^32) (count : ns.length = e.provider.readers.length) :
    let w := Scalar.values (arguments ns args steps cells frames calls)
    (Memory.gateMeter c.plan w).2 =
      (schedule c.plan).forRequest e ns (allowance steps cells frames) := by
  obtain ⟨quote,gate⟩ := c.priced args steps cells frames calls ns len count
  dsimp only
  by_cases ok : Within ns e.limit e.caps
  · obtain ⟨a,ha,va⟩ := quote.steps ok
    obtain ⟨b,hb,vb⟩ := quote.cells ok
    have frame : frames = 0 ↔ frames.toNat = 0 :=
      ⟨fun h => h ▸ rfl, fun h => BitVec.eq_of_toNat_eq h⟩
    have one : Scalar.values (arguments ns args steps cells frames calls) 1 = steps := rfl
    have two : Scalar.values (arguments ns args steps cells frames calls) 2 = cells := rfl
    have three : Scalar.values (arguments ns args steps cells frames calls) 3 = frames := rfl
    simp only [Schedule.forRequest, allowance, schedule, Memory.gateMeter,
      ite_eq_right (not_not_intro ok), ite_eq_right (not_not_intro (gate.mpr ok)),
      Saves.run, Saves.spent, noSaves, ha, hb, Expr.spent_of_flat _ _ flat.1,
      Expr.spent_of_flat _ _ flat.2, BitVec.lt_def, va, vb, one, two, three, frame,
      apply_ite Prod.snd]
    rfl
  · simp only [Schedule.forRequest, schedule, Memory.gateMeter,
      ite_eq_left ok, ite_eq_left (mt gate.mp ok)]

end Plugin.GateCode
end Lorenz
