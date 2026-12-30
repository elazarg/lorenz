import Lorenz.Plugin.Certificate

/-! Count the actual gate path, including the longest-reader computation
on length denials and only the prices reached by the invocation. -/
namespace Lorenz.Plugin.Memory
open Wasm (Env Cost Expr)

/- Compute the maximum length even on a denial. Its stack and control
depth fit within the two operands, comparison and conditional of the
first test. Each price test keeps one operand below the expression. -/
def inputTest (p : Plan) : Cost := ⟨p.overhead + 4,2,1⟩
def wordTest : Cost := ⟨3,1,1⟩
def ret : Cost := ⟨2,1,1⟩
def priceTest (e : Cost) : Cost := ⟨3+e.ops,e.stack+1,max 1 e.control⟩

def gateMeter (p : Plan) (w : Env) (saves : Batches := {}) : Option Bool × Cost :=
  let init := p.gateEnv w
  if p.limit < (init p.top).toNat then (some false,appendCost (inputTest p) ret)
  else
    let early := appendCost (inputTest p) (Saves.spent init p.arity saves.early)
    match Saves.run init p.arity saves.early with
    | none => (none,early)
    | some u =>
      let work := appendCost early (priceTest (p.steps.spent u))
      match p.steps.eval u with
      | none => (none,work)
      | some a =>
        if w 1 < a then (some false,appendCost work ret)
        else
          let next := p.arity + saves.early.length
          let late := appendCost work (Saves.spent u next saves.late)
          match Saves.run u next saves.late with
          | none => (none,late)
          | some v =>
            let space := appendCost late (priceTest (p.cells.spent v))
            match p.cells.eval v with
            | none => (none,space)
            | some b =>
              if w 2 < b then (some false,appendCost space ret)
              else
                let depth := appendCost space wordTest
                if w 3 = 0 then (some false,appendCost depth ret)
                else (some true,depth)

theorem gateMeter_gates (p : Plan) (w : Env) (saves : Batches := {}) :
    (gateMeter p w saves).1 = p.gates w saves := by
  simp only [gateMeter,Plan.gates,BitVec.lt_def,bind]
  split
  · rfl
  cases Saves.run (p.gateEnv w) p.arity saves.early
  · rfl
  rename_i u
  simp only [Option.bind_some]
  cases p.steps.eval u
  · rfl
  simp only [Option.bind_some]
  split
  · rfl
  cases Saves.run u (p.arity + saves.early.length) saves.late
  · rfl
  rename_i v
  simp only [Option.bind_some]
  cases p.cells.eval v
  · rfl
  simp only [Option.bind_some]
  split
  · rfl
  split
  · rename_i h
    rw [h]
    rfl
  · rename_i h
    have positive : 0 < (w 3).toNat :=
      Nat.pos_of_ne_zero fun z => h (BitVec.toNat_eq.mpr z)
    rw [decide_eq_true positive]
    rfl

end Lorenz.Plugin.Memory
