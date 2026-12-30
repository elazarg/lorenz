import Lorenz.Core

/-!
# Symbolic step prices for fixed-length loans

Every expression is monotone in the maximum initialized length. The printer
and numeric checker use the same expression. Addition and branch joins fold
constant operands so a straight-line scan prints as a single rate.
-/

namespace Lorenz.Loan

def bits (n : Nat) : Nat := if n = 0 then 0 else n.log2 + 1

theorem bits_mono {n m : Nat} (h : n ≤ m) : bits n ≤ bits m := by
  by_cases z : n = 0
  · simp [bits, z]
  have pos : m ≠ 0 := by omega
  simp only [bits, ite_eq_right z, ite_eq_right pos]
  exact Nat.succ_le_succ ((Nat.le_log2 pos).2 (Nat.le_trans (Nat.log2_self_le z) h))

inductive Bound where
  | lit (k : Nat)
  | size
  | depth
  /-- A zip with one reader fixed at length `k`. -/
  | capped (k : Nat)
  /-- Complete records of `d` words. A zero divisor yields zero. -/
  | rows (d : Nat)
  | add (a b : Bound)
  | mul (a b : Bound)
  | join (a b : Bound)
  deriving Repr, DecidableEq, Ord

namespace Bound

def eval (n : Nat) : Bound → Nat
  | .lit k => k
  | .size => n
  | .depth => bits n
  | .capped k => min n k
  | .rows d => n / d
  | .add a b => a.eval n + b.eval n
  | .mul a b => a.eval n * b.eval n
  | .join a b => max (a.eval n) (b.eval n)

theorem mono (b : Bound) {n m : Nat} (h : n ≤ m) : b.eval n ≤ b.eval m := by
  induction b with
  | lit => exact Nat.le_refl _
  | size => exact h
  | depth => exact bits_mono h
  | capped => simp only [eval]; omega
  | rows => exact Nat.div_le_div_right h
  | add _ _ a b => exact Nat.add_le_add a b
  | mul _ _ a b => exact Nat.mul_le_mul a b
  | join _ _ a b =>
    exact Nat.max_le.mpr ⟨Nat.le_trans a (Nat.le_max_left ..), Nat.le_trans b (Nat.le_max_right ..)⟩

private def append : Bound → Bound → Bound
  | .lit 0, y => y
  | x, .lit 0 => x
  | .mul (.lit a) .size, .mul (.lit b) .size => .mul (.lit (a+b)) .size
  | .mul (.lit a) .depth, .mul (.lit b) .depth => .mul (.lit (a+b)) .depth
  | x, y => .add x y

private theorem eval_append (n : Nat) (x y : Bound) :
    (x.append y).eval n = x.eval n + y.eval n := by
  unfold append
  split <;> simp [eval, Nat.add_mul]

private def parts : Bound → Bound × Nat
  | .lit k => (.lit 0, k)
  | .add x (.lit k) => (x,k)
  | x => (x,0)

private theorem eval_parts (n : Nat) (x : Bound) :
    x.parts.1.eval n + x.parts.2 = x.eval n := by
  unfold parts
  split <;> simp [eval]

/-- Collect the constant part of a sum without distributing products. -/
def plus (x y : Bound) : Bound :=
  (x.parts.1.append y.parts.1).append (.lit (x.parts.2 + y.parts.2))

@[simp] theorem eval_plus (n : Nat) (x y : Bound) :
    (x.plus y).eval n = x.eval n + y.eval n := by
  simp only [plus, eval_append, eval]
  have := eval_parts n x
  have := eval_parts n y
  omega

/-- If a constant arm already loses at length zero, it never wins. -/
def choice : Bound → Bound → Bound
  | .lit a, .lit b => .lit (max a b)
  | .lit a, y => if a ≤ y.eval 0 then y else .join (.lit a) y
  | x, .lit b => if b ≤ x.eval 0 then x else .join x (.lit b)
  | x, y => .join x y

@[simp] theorem eval_choice (n : Nat) (x y : Bound) :
    (x.choice y).eval n = max (x.eval n) (y.eval n) := by
  have hx := x.mono (Nat.zero_le n)
  have hy := y.mono (Nat.zero_le n)
  unfold choice
  split <;> (try split) <;> simp only [eval] at * <;> omega

/-- Render with the given length variable, leaving function names intact. -/
def renderAs (x : String) (p : Nat) : Bound → String
  | .lit k => toString k
  | .size => x
  | .depth => s!"bits({x})"
  | .capped k => s!"min({x},{k})"
  | .rows d => s!"rows({x},{d})"
  | .add a b =>
    let s := a.renderAs x 0 ++ " + " ++ b.renderAs x 0
    if p > 0 then "(" ++ s ++ ")" else s
  | .mul a b => a.renderAs x 1 ++ "*" ++ b.renderAs x 1
  | .join a b => "max(" ++ a.renderAs x 0 ++ ", " ++ b.renderAs x 0 ++ ")"

def render (p : Nat) : Bound → String := renderAs "n" p

instance : ToString Bound := ⟨render 0⟩

end Bound
end Lorenz.Loan
