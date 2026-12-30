import Lorenz.Plugin.Code
import Lorenz.Plugin.Scalar

/-!
# Local access by a cursor

An advance writes only the stream's bindings. A merge uses two private
head slots while evaluating its comparison. They shadow the comparison
names for that expression alone, including when the item reuses a name.
-/
namespace Lorenz.Plugin
open Wasm (Expr Word Env)

def Traversal.scoped (readers slots : Nat) : Traversal → Bool
  | .each r i => decide (r < readers ∧ 4 + readers ≤ i ∧ i < slots)
  | .zip a b x y =>
    decide (a < readers ∧ b < readers ∧ 4 + readers ≤ x ∧ x < slots ∧
      4 + readers ≤ y ∧ y < slots)
  | .merge a b x y e i =>
    decide (a < readers ∧ b < readers ∧ x < slots ∧ y < slots ∧
      4 + readers ≤ i ∧ i < slots) && readsBelow slots e
  | .times n => decide (n < 2^32)
  | .down n i => decide (n < 2^32 ∧ 4 + readers ≤ i ∧ i < slots)

def heads (cur x y : Nat) : Expr → Expr
  | .const w => .const w
  | .get i => .get (if i = y then cur+3 else if i = x then cur+2 else i)
  | .eqz e => .eqz (heads cur x y e)
  | .bin op a b => .bin op (heads cur x y a) (heads cur x y b)
  | .select a b c => .select (heads cur x y a) (heads cur x y b) (heads cur x y c)
  | .branch c a b => .branch (heads cur x y c) (heads cur x y a) (heads cur x y b)

variable {e : Expr} {x y cur slots : Nat} {physical logical : Env} {a b : Word}

theorem heads_eval (safe : readsBelow slots e = true)
    (same : ∀ i, i < slots → physical i = logical i)
    (left : physical (cur+2) = a) (right : physical (cur+3) = b) :
    (heads cur x y e).eval physical = e.eval (Wasm.store (Wasm.store logical x a) y b) := by
  induction e with
  | const => rfl
  | get i =>
    have hi : i < slots := of_decide_eq_true safe
    by_cases r : i = y
    · simp [heads,Expr.eval,Wasm.store,r,right]
    · by_cases l : i = x
      · simp only [heads,Expr.eval,Wasm.store,ite_eq_right r,ite_eq_left l,left]
      · simp only [heads,Expr.eval,Wasm.store,ite_eq_right r,ite_eq_right l,same i hi]
  | eqz _ ih => rw [heads,Expr.eval,Expr.eval,ih safe]
  | bin _ _ _ hx hy =>
    obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp safe
    rw [heads,Expr.eval,Expr.eval,hx p,hy q]
  | select _ _ _ hx hy hz | branch _ _ _ hx hy hz =>
    obtain ⟨pq,r⟩ := Bool.and_eq_true_iff.mp safe
    obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp pq
    rw [heads,Expr.eval,Expr.eval,hx p,hy q,hz r]

theorem heads_spent (safe : readsBelow slots e = true)
    (same : ∀ i, i < slots → physical i = logical i)
    (left : physical (cur+2) = a) (right : physical (cur+3) = b) :
    (heads cur x y e).spent physical = e.spent (Wasm.store (Wasm.store logical x a) y b) := by
  induction e with
  | const | get => rfl
  | eqz _ ih => rw [heads,Expr.spent,Expr.spent,ih safe]
  | bin _ _ _ hx hy =>
    obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp safe
    rw [heads,Expr.spent,Expr.spent,hx p,hy q]
  | select _ _ _ hx hy hz | branch _ _ _ hx hy hz =>
    obtain ⟨pq,r⟩ := Bool.and_eq_true_iff.mp safe
    obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp pq
    rw [heads,Expr.spent,Expr.spent,hx p,hy q,hz r] <;>
      rw [heads_eval (x := x) (y := y) p same left right]

end Lorenz.Plugin
