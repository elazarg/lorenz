import Lorenz.Owner.Scan

/-!
# Observe one allocating pass

The observation includes the scratch words, their count, the scalar
result and the work of one pass. A retry can reuse all four only after
proving agreement for the same reader and arguments.
-/
namespace Lorenz.Owner
open Scalar

def Symbol.original : Nat → Symbol → Bool
  | 0, .pair (.pair _ (.words [])) _ => true
  | k+1, .pair _ rest => rest.original k
  | _, _ => false

theorem Symbol.original_ok (xs : List Word) (v : Env) (μ : Rewrite) (k : Nat) (a : Symbol)
    (ok : a.original k) : Plan.read k (a.eval xs v μ) = xs := by
  induction k, a using original.induct with
  | case1 => simp [eval,Plan.read,Runs.eval]
  | case2 _ _ _ ih => exact ih ok
  | case3 => simp only [original, *,Bool.false_eq_true] at ok

structure Emission where
  func : Stream.Func
  args : List Expr
  limit : Nat

namespace Emission

def words (q : Emission) (v : Env) := q.args.map (·.eval v)

def steps (q : Emission) :=
  (Quantity.read (.var Loan.Measured.tally)).cap (q.func.cost q.limit)

def width (q : Emission) :=
  (Quantity.read (.var "$width")).cap (q.func.width q.limit)

def value : Quantity := .read (.var (Loan.Measured.slot "$result"))

def Agrees (q : Emission) (xs : List Word) (v : Env) (μ : Rewrite) : Prop :=
  let args := q.words v
  q.func.run [xs] args = (μ.output v,v (Loan.Measured.slot "$result")) ∧
    (q.func.pass [xs] args).2.steps.peak = q.steps.eval v ∧
    q.width.eval v = (μ.output v).length

instance (q : Emission) (xs : List Word) (v : Env) (μ : Rewrite) :
    Decidable (q.Agrees xs v μ) := by unfold Agrees; infer_instance

def prepare (n : Quantity) (fs : List (String × Static.Kind)) (key : String)
    (pos : Nat) (args : Args) (a : Symbol) (f : Stream.Func)
    (length : Quantity := .lit 0) : Option Emission := do
  if !a.original pos then none else
    let m := Symbol.put (Symbol.names n fs a) s!"len({key})" length
    let es ← Symbol.arguments m args
    return ⟨f,es,n.high⟩

theorem prepare_ok {xs : List Word} {v : Env} {n : Quantity} (len : n.eval v = xs.length)
    (μ : Rewrite) {fs : List (String × Static.Kind)} {key : String} {pos : Nat} {args : Args}
    {a : Symbol} {f : Stream.Func} {length : Quantity} {q : Emission}
    (ok : prepare n fs key pos args a f length = some q) :
    Plan.read pos (a.eval xs v μ) = xs ∧
      (args.run (Scalar.put (Plan.env fs (a.eval xs v μ)) s!"len({key})"
        (BitVec.ofNat 32 (length.eval v)))).1 = q.words v ∧ f = q.func := by
  unfold prepare at ok
  split at ok
  · contradiction
  rename_i original
  simp only [Bool.not_eq_true',Bool.not_eq_false] at original
  simp only [Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
  obtain ⟨es,he,rfl⟩ := ok
  have hw := Symbol.arguments_ok _ v _ he
  rw [Symbol.values_put,Symbol.names_eval (μ := μ) len] at hw
  exact ⟨Symbol.original_ok xs v μ pos a original,hw,rfl⟩

end Emission
end Lorenz.Owner
