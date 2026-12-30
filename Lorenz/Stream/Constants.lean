import Lorenz.Stream.Model

/-! Constant propagation for pure stream expressions. The pass never
executes a helper. Only its arguments matter for dependency checks. -/
namespace Lorenz.Stream.Prefix
open Scalar

private def fold (e : Expr) : Expr :=
  match e with
  | .unary op (.lit a) => .lit (op.eval a)
  | .bin op (.lit a) (.lit b) => .lit (op.eval a b)
  | .bin .add (.lit a) x | .bin .add x (.lit a) => if a = 0 then x else e
  | .select (.lit t) x y => if t != 0 then x else y
  | _ => e

private theorem fold_eval (e : Expr) (v : Env) : (fold e).eval v = e.eval v := by
  unfold fold
  split <;> try rfl
  all_goals split <;> simp_all [Expr.eval, Expr.run, Bin.eval]

private theorem fold_cost (e : Expr) : (fold e).cost ≤ e.cost := by
  unfold fold
  split <;> (try split) <;> (try simp only [Expr.cost]) <;> omega

def reduce (m : String → Option Word) : Expr → Expr
  | .var k => match m k with
    | some x => .lit x
    | none => .var k
  | .unary op x => fold (.unary op (reduce m x))
  | .bin op x y => fold (.bin op (reduce m x) (reduce m y))
  | .select t x y => fold (.select (reduce m t) (reduce m x) (reduce m y))
  | e => e

private theorem bin_eval (op : Bin) (x y : Expr) (v : Env) :
    (Expr.bin op x y).eval v = op.eval (x.eval v) (y.eval v) := rfl

private theorem select_eval (t x y : Expr) (v : Env) :
    (Expr.select t x y).eval v = if t.eval v != 0 then x.eval v else y.eval v := rfl

theorem reduce_eval (m : String → Option Word) (v : Env)
    (h : ∀ k x, m k = some x → v k = x) (e : Expr) : (reduce m e).eval v = e.eval v := by
  cases e with
  | lit | call => rfl
  | var k =>
    rw [reduce]
    split
    · next eq => exact (h _ _ eq).symm
    · rfl
  | unary op x =>
    rw [reduce, fold_eval]
    exact congrArg op.eval (reduce_eval m v h x)
  | bin op x y =>
    rw [reduce, fold_eval, bin_eval, bin_eval, reduce_eval m v h x, reduce_eval m v h y]
  | select t x y =>
    rw [reduce, fold_eval, select_eval, select_eval, reduce_eval m v h t,
      reduce_eval m v h x, reduce_eval m v h y]

theorem reduce_cost (m : String → Option Word) (e : Expr) : (reduce m e).cost ≤ e.cost := by
  cases e with
  | lit | call => exact Nat.le_refl _
  | var k => rw [reduce]; split <;> exact Nat.le_refl _
  | unary _ x =>
    rw [reduce]
    exact Nat.le_trans (fold_cost _) (Nat.add_le_add_right (reduce_cost m x) _)
  | bin _ x y =>
    rw [reduce]
    exact Nat.le_trans (fold_cost _) (Nat.add_le_add_right
      (Nat.add_le_add (reduce_cost m x) (reduce_cost m y)) _)
  | select t x y =>
    rw [reduce]
    exact Nat.le_trans (fold_cost _) (Nat.add_le_add_right
      (Nat.add_le_add (Nat.add_le_add (reduce_cost m t) (reduce_cost m x)) (reduce_cost m y)) _)

mutual
def independent (key : String) : Expr → Bool
  | .lit _ => true
  | .var k => k != key
  | .unary _ x => independent key x
  | .bin _ x y => independent key x && independent key y
  | .select t x y => independent key t && independent key x && independent key y
  | .call _ args => independentArgs key args

private def independentArgs (key : String) : Args → Bool
  | .nil => true
  | .cons x xs => independent key x && independentArgs key xs
end

mutual
theorem independent_eval {key e} (h : independent key e) {a b : Env}
    (same : ∀ k, k ≠ key → a k = b k) : e.eval a = e.eval b := by
  cases e with
  | lit => rfl
  | var k => exact same k (bne_iff_ne.mp h)
  | unary op x => exact congrArg op.eval (independent_eval (e := x) h same)
  | bin op x y =>
    simp only [independent, Bool.and_eq_true] at h
    rw [bin_eval, bin_eval, independent_eval h.1 same, independent_eval h.2 same]
  | select t x y =>
    simp only [independent, Bool.and_eq_true] at h
    rw [select_eval, select_eval, independent_eval h.1.1 same,
      independent_eval h.1.2 same, independent_eval h.2 same]
  | call f args =>
    exact congrArg (fun xs => (f.run xs).1) (independentArgs_eval (xs := args) h same)

private theorem independentArgs_eval {key xs} (h : independentArgs key xs) {a b : Env}
    (same : ∀ k, k ≠ key → a k = b k) : (xs.run a).1 = (xs.run b).1 := by
  cases xs with
  | nil => rfl
  | cons x rest =>
    simp only [independentArgs, Bool.and_eq_true] at h
    change x.eval a :: (rest.run a).1 = x.eval b :: (rest.run b).1
    rw [independent_eval h.1 same, independentArgs_eval h.2 same]
end

end Lorenz.Stream.Prefix
