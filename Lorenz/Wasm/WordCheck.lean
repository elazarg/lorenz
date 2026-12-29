import Lorenz.Wasm.Shared
import Lorenz.Wasm.Analyze
import Lorenz.Wasm.Certificate

/-!
# Word translation validation and feedback

Proof flow is acyclic. First establish the original helper's denotation
without assuming any new result bound. Then prove the decoded artifact
equivalent for arbitrary 32-bit arguments. Only now can the range recovered
from the artifact discharge an obligation about the original helper.
-/
namespace Lorenz.Wasm.Kernel
open Scalar (Helper)

abbrev Source (h : Helper) := {t : Term // ∀ xs, (h.run xs).1 = t.eval (Scalar.values xs)}

abbrev Program (h : Helper) := {b : Block //
  ∀ xs, (h.run xs).1 = b.eval (Scalar.values xs) h.params.length}

def program (h : Helper) (view := Scalar.View.linked) : Except String (Program h) := do
  if let some (t,_) := (h.implementation view).run 262144 then
    return ⟨⟨[],t.val⟩,t.property⟩
  match eq : h.result with
  | some t => return ⟨⟨[],t⟩,fun xs => h.correct xs t eq⟩
  | none =>
    if let some (b,_) := (Block.extract h view).run 65536 then return b
    throw s!"inconclusive: '{h.name}' exceeds the word compiler's symbolic fragment or budget"

/-- An interface for consumers requiring a single expression. The word
backend can also use programs that have no affordable projection. -/
def source (h : Helper) (view := Scalar.View.linked) : Except String (Source h) := do
  let b ← program h view
  let some ⟨t,eq⟩ := b.val.project h.params.length
    | throw s!"inconclusive: '{h.name}' exceeds the formula projection budget"
  return ⟨t,fun xs => (b.property xs).trans (eq (Scalar.values xs)).symm⟩

def spec (h : Helper) : Spec := fun m env w =>
  m.arity = h.params.length ∧ m.image = .empty ∧
  ∀ xs, env = Scalar.values xs → (h.run xs).1 = w

private def unknown : Domain := fun _ => .any

private theorem allInputs (env : Env) : unknown.Models env := fun _ => Range.any_ok _

private def bound (m : Module) : Cost :=
  match m.body.analyze unknown m.arity with
  | some q => q.cost
  | none => m.body.cost

private theorem covers (m : Module) (env : Env) : (m.body.spent env m.arity).Le (bound m) := by
  unfold bound
  split
  · rename_i _ eq
    obtain ⟨_,_,_,cost⟩ := Body.analyze_sound eq (allInputs env)
    exact cost
  · exact Body.spent_le ..

variable {h : Helper} {bytes : ByteArray}

/-- Recover the candidate's meaning without asking the emitter which
lowering or local allocation it chose. -/
def validateProgram (original : Program h) (bytes : ByteArray) :
    Except String (Certificate (spec h) bytes) := do
  match read : decode bytes with
  | .error e => throw e
  | .ok m =>
    if abi : m.arity = h.params.length ∧ m.image = .empty then
      let some ⟨t,proof⟩ := Block.read m.arity m.body original.val.writes.isEmpty
        | throw "inconclusive: unsafe, unsupported or oversized word computation"
      let some ⟨_,eq⟩ := original.val.compare t m.arity
        | throw s!"inconclusive: cannot prove the binary implements '{h.name}'"
      return ⟨m,read,bound m,.empty abi.2,by
        intro env
        refine ⟨t.eval env m.arity,proof env,covers m env,abi.1,abi.2,?_⟩
        rintro xs rfl
        rw [original.property xs,← eq]
        exact congrArg (original.val.eval _) abi.1.symm⟩
    else throw s!"expected a word result, {h.params.length} parameters and no memory"

def validate (original : Source h) (bytes : ByteArray) :
    Except String (Certificate (spec h) bytes) :=
  validateProgram ⟨⟨[],original.val⟩,original.property⟩ bytes

abbrev Bound (h : Helper) := {n : Nat // ∀ xs, (h.run xs).1.toNat ≤ n}

/-- Feed an inferred machine range back to Lorenz. If range analysis has no
answer the original published bound remains available. -/
def feedback (c : Certificate (spec h) bytes) : Bound h :=
  match analyzed : c.target.body.analyze unknown c.target.arity with
  | none => ⟨h.upper,h.bounded⟩
  | some q => ⟨min h.upper q.range.hi,by
    intro xs
    obtain ⟨w,eval,_,_,_,sameValue⟩ := c.sound (Scalar.values xs)
    obtain ⟨v,run,range,_⟩ := Body.analyze_sound analyzed (allInputs (Scalar.values xs))
    have eq : w = v := Option.some.inj (eval.symm.trans run)
    refine Nat.le_min.mpr ⟨h.bounded xs,?_⟩
    rw [sameValue xs rfl,eq]
    exact range.2⟩

/-- The caller can pay the helper's published Lorenz bill even if the actual
source debit depends on the input. The target grant is separate. -/
theorem paid (c : Certificate (spec h) bytes) (xs : List Word) (limit : Bill)
    (funded : c.bill.Fits limit) (n : Nat) (enough : h.cost ≤ n) :
    ∃ w left, execute bytes (Scalar.values xs) limit = some (w,left) ∧
      h.within xs n = some (w,(h.run xs).2) ∧ w.toNat ≤ (feedback c).val := by
  obtain ⟨w,left,exec,_,_,_,_,result⟩ := c.run (Scalar.values xs) limit funded
  refine ⟨_,left,exec,?_,?_⟩
  · rw [← result xs rfl,h.within_spec,Scalar.limit,ite_eq_left (Nat.le_trans (h.paid xs) enough)]
  · rw [← result xs rfl]
    exact (feedback c).property xs

end Lorenz.Wasm.Kernel
