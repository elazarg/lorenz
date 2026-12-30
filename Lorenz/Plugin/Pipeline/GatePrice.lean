import Lorenz.Plugin.Pipeline.Admission
import Lorenz.Plugin.GatePrice

/-!
# Exact admission prices with shared assignments and branches

Only a branch can change the price of an expression. Agreement on the
zero tests of its branch conditions suffices to transfer a measured
price to an entire class of inputs.
-/
namespace Lorenz
namespace Wasm

def Expr.conditions : Expr → List Expr
  | .const _ | .get _ => []
  | .eqz x => x.conditions
  | .bin _ x y => x.conditions ++ y.conditions
  | .select x y c => x.conditions ++ y.conditions ++ c.conditions
  | .branch c x y => c :: (c.conditions ++ x.conditions ++ y.conditions)

theorem Expr.spent_congr {e : Expr} {w v : Env}
    (same : ∀ c ∈ e.conditions, c.eval w = some 0 ↔ c.eval v = some 0) :
    e.spent w = e.spent v := by
  induction e with
  | const | get => rfl
  | eqz x ih => rw [spent,spent,ih same]
  | bin _ x y hx hy =>
    simp only [conditions,List.forall_mem_append] at same
    rw [spent,spent,hx same.1,hy same.2]
  | select x y c hx hy hc =>
    simp only [conditions,List.forall_mem_append] at same
    rw [spent,spent,hx same.1.1,hy same.1.2,hc same.2]
  | branch c x y hc hx hy =>
    simp only [conditions,List.forall_mem_cons,List.forall_mem_append] at same
    simp only [spent,hc same.2.1.1,hx same.2.1.2,hy same.2.2,same.1]

end Wasm

namespace Plugin.Pipeline
open Wasm

def pricesAt (p : Plan) (w : Env) (saves : Batches) : GateCode.Schedule :=
  let l := Memory.inputTest p
  let start := p.gateEnv w
  let u := Saves.values start p.arity saves.early
  let early := appendCost l (Saves.spent start p.arity saves.early)
  let a := appendCost early (Memory.priceTest (p.steps.spent u))
  let next := p.arity + saves.early.length
  let v := Saves.values u next saves.late
  let late := appendCost a (Saves.spent u next saves.late)
  let b := appendCost late (Memory.priceTest (p.cells.spent v))
  let f := appendCost b Memory.wordTest
  ⟨appendCost l Memory.ret,appendCost a Memory.ret,appendCost b Memory.ret,
    appendCost f Memory.ret,f⟩

theorem Prepared.paid {c : Pipeline} (a : Prepared c)
    (ns : List Nat) (args : List Word) (steps cells frames calls : Word)
    (len : span ns < 2^32) (count : ns.length = c.readers) (arity : args.length = c.params) :
    let p := a.image.gate
    let w := Scalar.values (arguments ns args steps cells frames calls)
    let s := pricesAt p w a.saves
    let q := c.quote ns args
    (Memory.gateMeter p w a.saves).2 =
      if ¬ Within ns c.limit c.caps then s.lengths
      else if steps.toNat < q.steps then s.steps
      else if cells.toNat < q.cells then s.cells
      else if frames = 0 then s.frames
      else s.admitted := by
  have gate := a.accepts_iff ns args steps cells frames calls len count
  by_cases ok : Within ns c.limit c.caps
  · obtain ⟨u,v,early,late,⟨x,hx,vx⟩,y,hy,vy⟩ :=
      a.priced ns args steps cells frames calls ok count arity
    have one : Scalar.values (arguments ns args steps cells frames calls) 1 = steps := rfl
    have two : Scalar.values (arguments ns args steps cells frames calls) 2 = cells := rfl
    have three : Scalar.values (arguments ns args steps cells frames calls) 3 = frames := rfl
    simp only [pricesAt, Memory.gateMeter, Saves.values, ite_eq_right (not_not_intro ok),
      ite_eq_right (not_not_intro (gate.mpr ok)), early, late, Option.getD_some, hx, hy,
      BitVec.lt_def, vx, vy, one, two, three, apply_ite Prod.snd]
  · simp only [pricesAt, Memory.gateMeter, ite_eq_left ok, ite_eq_left (mt gate.mp ok)]

end Plugin.Pipeline
end Lorenz
