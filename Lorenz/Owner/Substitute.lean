import Lorenz.ScalarSize
import Lorenz.Owner.Symbol

/-!
# Substitution for scalar edits

Word arithmetic keeps the language's wrapping semantics. The work charged
is the work of the original expression. A helper may have a data-dependent
cost, so this pass declines helper calls.
-/
namespace Lorenz.Owner.Symbol
open Scalar

private def expand (m : Names) : Expr → Option Expr
  | .lit x => some (.lit x)
  | .var k => if (m k).safe then some (m k).emit else none
  | .unary op x => return .unary op (← expand m x)
  | .bin op x y => return .bin op (← expand m x) (← expand m y)
  | .select c x y => return .select (← expand m c) (← expand m x) (← expand m y)
  | .call .. => none

private theorem subst_run (m : Names) (v : Env) (e : Expr) {r : Expr}
    (ok : expand m e = some r) :
    e.run (values m v) = (r.eval v, e.cost) := by
  cases e with
  | lit x => cases ok; rfl
  | var k =>
    rw [expand] at ok
    split at ok
    · rename_i safe
      cases ok
      simp only [Expr.run,values,← Quantity.emit_ok safe v,BitVec.ofNat_toNat,BitVec.setWidth_eq,Expr.cost]
    · contradiction
  | unary op x =>
    simp only [expand,Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
    obtain ⟨u,h,rfl⟩ := ok
    simp only [Expr.run,subst_run m v x h,Expr.cost,Expr.eval]
  | bin op x y =>
    simp only [expand,Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
    obtain ⟨u,h,w,k,rfl⟩ := ok
    simp only [Expr.run,subst_run m v x h,subst_run m v y k,Expr.cost,Expr.eval]
  | select c x y =>
    simp only [expand,Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
    obtain ⟨t,f,u,h,w,k,rfl⟩ := ok
    simp only [Expr.run,subst_run m v c f,subst_run m v x h,subst_run m v y k,Expr.cost,Expr.eval]
  | call => contradiction

/-- Avoid repeatedly substituting a shared expression whose expanded
tree is already larger than the checker can process. -/
def substitute (m : Names) (e : Expr) : Option Expr :=
  (expand m e).filter fun r => (r.visitTree.run 32768).isSome

theorem substitute_ok {xs : List Word} {v : Env} {n : Quantity} (len : n.eval v = xs.length)
    (fs : List (String × Static.Kind)) (a : Symbol) (e : Expr) {r : Expr} {μ : Rewrite}
    (ok : substitute (names n fs a) e = some r) :
    e.run (Plan.env fs (a.eval xs v μ)) = (r.eval v,e.cost) := by
  rw [← names_eval len]
  exact subst_run _ v e (Option.filter_eq_some_iff.mp ok).1

def arguments (m : Names) : Args → Option (List Expr)
  | .nil => some []
  | .cons x rest => return (← substitute m x) :: (← arguments m rest)

theorem arguments_ok (m : Names) (v : Env) (xs : Args) {es : List Expr}
    (ok : arguments m xs = some es) :
    (xs.run (values m v)).1 = es.map (·.eval v) := by
  cases xs with
  | nil => cases ok; rfl
  | cons e xs =>
    simp only [arguments, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ok
    obtain ⟨r,hr,ys,hy,rfl⟩ := ok
    simp only [Args.run, subst_run m v e (Option.filter_eq_some_iff.mp hr).1,
      List.map_cons, arguments_ok m v xs hy]

end Lorenz.Owner.Symbol
