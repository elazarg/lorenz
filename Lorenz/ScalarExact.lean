import Lorenz.Wasm.Shared

/-! Exact source promises and replacements share the compiler's
verified word equalities. Both compare public formulas. A callee's
private implementation is never an input to the comparison. -/
namespace Lorenz.Scalar

def Term.equivalent (x y : Term Nat) : Bool :=
  x.agrees y || Wasm.Kernel.same x y

theorem Term.equivalent_sound {x y : Term Nat} (ok : x.equivalent y)
    (env : Nat → Word) : x.eval env = y.eval env := by
  simp only [equivalent,Bool.or_eq_true] at ok
  exact ok.elim (fun p => agrees_sound p env) (fun p => Wasm.Kernel.same_sound p env)

def Helper.preserves (a b : Helper) : Bool :=
  match b.result with
  | none => true
  | some t => a.result.any (fun u => u.equivalent t)

theorem Helper.preserves_sound {a b : Helper} (ok : a.preserves b = true)
    (xs : List Word) (t : Term Nat) (promise : b.result = some t) :
    (a.run xs).1 = t.eval (values xs) := by
  simp only [preserves, promise] at ok
  cases h : a.result with
  | none => simp [h] at ok
  | some u =>
    simp only [h, Option.any_some] at ok
    exact (a.correct xs u h).trans (Term.equivalent_sound ok _)

/-- Formulas in a public interface refer to slots in the argument list. -/
def Expr.promise (e : Expr) (params : List String) : Option (Term Nat) := do
  let (t,_) ← e.symbol.run 65536
  guard (t.val.nodes ≤ 1024)
  return t.val.subst (argument params)

private def Helper.publicBody (h : Helper) :
    Option {t : Term Nat // ∀ xs, (h.run xs).1 = t.eval (values xs)} := do
  if let some (t,_) := (h.implementation .contract).run 65536 then return t
  let (b,_) ← (Wasm.Kernel.Block.extract h .contract).run 65536
  let ⟨t,eq⟩ ← b.val.project h.params.length
  guard (t.nodes ≤ 1024)
  return ⟨t,fun xs => (b.property xs).trans (eq (values xs)).symm⟩

/-- The same test guards suggestions recovered from compiled code and
formulas written by a library author. Nothing from the new formula is
assumed while extracting the body or checking its callees. -/
def Helper.proveFormula (h : Helper) (claim : Term Nat) :
    Except String { _ok : Unit // ∀ xs, (h.run xs).1 = claim.eval (values xs) } := do
  let some ⟨t,ok⟩ := h.publicBody
    | throw s!"'{h.name}' cannot establish exact result within the symbolic fragment and budget"
  if yes : t.equivalent claim then
    return ⟨(),fun xs => (ok xs).trans (Term.equivalent_sound yes (values xs))⟩
  throw s!"'{h.name}' exact result unproved"

def WordCode.Answer.certify (a : Answer) (name : String) (params : List String)
    (claim : Term Nat) : Except String Helper := do
  let helper := a.helper name params
  let proof ← helper.proveFormula claim
  return {helper with
    result := some claim
    correct := by
      intro xs goal he
      cases he
      exact proof.property xs}

end Lorenz.Scalar
