import Lorenz.Wasm.Decode

/-!
# The common contract for a compiled artifact

The bytes are part of the type. The result relation names the required
calling convention and observations. The checker supplies a resource
bound and a proof over all argument values. The optimizer supplies neither
of the premises to `Certificate.run`.
-/
namespace Lorenz.Wasm

abbrev Spec := Module → Env → Word → Prop

structure Certificate (spec : Spec) (bytes : ByteArray) where
  target : Module
  decoded : decode bytes = .ok target
  bound : Cost
  sound : ∀ env, ∃ w,
    target.body.eval env target.arity = some w ∧
    (target.body.spent env target.arity).Le bound ∧ spec target env w

namespace Certificate
variable {spec : Spec} {bytes : ByteArray}

def bill (c : Certificate spec bytes) := c.target.price bytes.size c.bound

/-- Each admissible limit includes all locals, linear memory, module bytes,
control labels and operands. Count the dispatch and return instructions. -/
theorem run (c : Certificate spec bytes) (env : Env) (limit : Bill) (fits : c.bill.Fits limit) :
    ∃ w left, execute bytes env limit = some (w,left) ∧
      limit.ops = left + (c.target.body.spent env c.target.arity).ops ∧
      limit.ops ≤ left + c.bound.ops ∧ spec c.target env w := by
  obtain ⟨w,eval,spent,ok⟩ := c.sound env
  obtain ⟨left,exec,charged⟩ := Module.funded_path eval spent fits
  refine ⟨w,left,?_,charged,?_,ok⟩
  · rw [execute,c.decoded]
    exact exec
  · rw [charged]
    exact Nat.add_le_add_left spent.1 _

theorem enough (c : Certificate spec bytes) (env : Env) :
    ∃ w left, execute bytes env c.bill = some (w,left) ∧ spec c.target env w := by
  obtain ⟨w,k,ok,_,_,result⟩ := c.run env _ (Bill.refl _)
  exact ⟨w,k,ok,result⟩

end Certificate
end Lorenz.Wasm
