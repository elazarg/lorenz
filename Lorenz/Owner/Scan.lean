import Lorenz.Owner.Substitute
import Lorenz.Loan.Measured.Names

/-!
# One observed scan

A source loan sees the input followed by any earlier committed words.
Its step count may depend on every element. Keep that count separate
from the public bound, which only limits the counter's range.
-/
namespace Lorenz.Owner
open Scalar

/-- A small static suffix can be visited directly after the input loop.
Bound expansion before creating any list of repeated words. -/
def Runs.literals : Nat → Runs → Option (List Word)
  | _, [] => some []
  | remaining, (.lit w,.lit x)::rs => do
    if w > remaining then none else
      return List.replicate w (BitVec.ofNat 32 x) ++ (← literals (remaining-w) rs)
  | _, _ => none

theorem Runs.literals_ok (k : Nat) (rs : Runs) (v : Env) {tail : List Word}
    (h : literals k rs = some tail) : eval rs v = tail := by
  induction k, rs using literals.induct generalizing tail with
  | case1 => cases h; rfl
  | case2 => simp only [literals, *, ite_true, reduceCtorEq] at h
  | case3 _ w x _ no ih =>
    simp only [literals, ite_eq_right no, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨ys,he,rfl⟩ := h
    exact congrArg (List.append (List.replicate w (BitVec.ofNat 32 x))) (ih he)
  | case4 => simp only [literals, *, reduceCtorEq] at h

structure Scan where
  func : Loan.Func
  tail : List Word
  args : List Expr
  limit : Nat

namespace Scan

def words (q : Scan) (v : Env) := q.args.map (·.eval v)

def ceiling (q : Scan) := q.func.cost (q.limit + q.tail.length)

def steps (q : Scan) := (Quantity.read (.var Loan.Measured.tally)).cap q.ceiling

def Agrees (q : Scan) (xs : List Word) (v : Env) (μ : Rewrite) : Prop :=
  let input := xs ++ q.tail
  let args := q.words v
  q.func.run input [] args = (μ.apply input,0) ∧
    (q.func.execute input [] args).2.steps.peak = q.steps.eval v

instance (q : Scan) (xs : List Word) (v : Env) (μ : Rewrite) :
    Decidable (q.Agrees xs v μ) := by unfold Agrees; infer_instance

def prepare (n : Quantity) (fs : List (String × Static.Kind)) (key : String)
    (args : Args) (rs : Runs) (a : Symbol) (f : Loan.Func) : Option Scan := do
  let tail ← Runs.literals 64 rs
  let m := Symbol.put (Symbol.names n fs a) s!"len({key})" (n.add (.lit tail.length))
  let es ← Symbol.arguments m args
  return ⟨f,tail,es,n.high⟩

end Scan
end Lorenz.Owner
