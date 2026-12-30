import Lorenz.Owner.Paths

/-! Planning has observed the scratch words and prices. Check the
reservation branches, including the zero-width case, against the source. -/
namespace Lorenz.Owner
open Scalar

theorem Paths.produce_ok {xs : List Word} {v : Env} {μ : Rewrite} {q : Emission}
    (paid : q.Agrees xs v μ) (a : Symbol) (work limit : Nat) (s : Space) :
    ((produce q a work limit s).pick v xs μ).map (Leaf.eval xs v μ) =
      some (Plan.produce [] 0 (a.eval xs v μ) (q.func.run [xs] (q.words v)) limit
        ((Usage.tick work).seq (.tick (q.func.pass [xs] (q.words v)).2.steps.peak)) (s.eval v)) := by
  obtain ⟨out,steps,width⟩ := paid
  have fits : (μ.output v).length < 2^32 := by rw [Rewrite.output_length]; exact BitVec.isLt _
  simp only [produce,pick_choose,Space.threshold_le,Plan.produce,out,steps,width,Quantity.eval_lit,
    fits,and_true,List.length_nil,List.nil_append,Nat.zero_add,Nat.add_zero,Nat.mul_zero,
    Nat.max_eq_left (Nat.zero_le _),Nat.sub_self]
  split
  · by_cases empty : (μ.output v).length = 0
    · simp [empty,pick,Leaf.eval,Symbol.eval,Emission.value,Expr.eval,Expr.run,width,
        Usage.tick,Demand.ofGate,Demand.zero]
    · split <;> simp [-Rewrite.output_length,empty,pick,Leaf.eval,Symbol.eval,Emission.value,Expr.eval,Expr.run,width]
  · simp [pick,Leaf.eval,Symbol.eval]

theorem Paths.extend_ok {xs : List Word} {v : Env} {μ : Rewrite} {q : Emission}
    (paid : q.Agrees xs v μ) (d spare : Quantity) (a : Symbol) (work limit : Nat) (s : Space) :
    ((extend q d spare a work limit s).pick v xs μ).map (Leaf.eval xs v μ) =
      some (Plan.produce (μ.prefix (d.eval v)) (spare.eval v) (a.eval xs v μ)
        (q.func.run [xs] (q.words v)) limit
        ((Usage.tick work).seq (.tick (q.func.pass [xs] (q.words v)).2.steps.peak)) (s.eval v)) := by
  obtain ⟨out,steps,width⟩ := paid
  have fits : (μ.output v).length < 2^32 := by rw [Rewrite.output_length]; exact BitVec.isLt _
  simp only [extend,pick_choose,Space.threshold_le,Plan.produce,out,steps,Quantity.eval_lit,
    Quantity.eval_add,Quantity.eval_max,width,fits,and_true,Rewrite.prefix_length,Nat.two_mul]
  split
  · split
    · simp [pick,Leaf.eval,Symbol.eval,Emission.value,Expr.eval,Expr.run,width]
    · split <;> simp [pick,Leaf.eval,Symbol.eval,Emission.value,Expr.eval,Expr.run,width]
  · simp [pick,Leaf.eval,Symbol.eval]

end Lorenz.Owner
