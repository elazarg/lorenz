import Lorenz.Wasm.ReceiptBudget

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
  reads : ReceiptBound target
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

/-- Metering receipt input is separate from execution in the machine.
The reader starts at the pointer returned by that execution. -/
theorem run_receipt (c : Certificate spec bytes) (env : Env) (limit : Bill)
    (fits : c.bill.Fits limit) (pool : c.target.image ≠ .empty) :
    ∃ ptr left out n, execute bytes env limit = some (ptr,left) ∧
      lookupMeasured c.target.image ptr = .ok (out,n) ∧ n ≤ c.reads.bytes ∧
      spec c.target env ptr := by
  obtain ⟨ptr,eval,spent,ok⟩ := c.sound env
  obtain ⟨left,exec,_⟩ := Module.funded_path eval spent fits
  obtain ⟨out,n,read,le⟩ := c.reads.covers env ptr eval pool
  exact ⟨ptr,left,out,n,by rw [execute,c.decoded]; exact exec,read,le,ok⟩

end Certificate
end Lorenz.Wasm
