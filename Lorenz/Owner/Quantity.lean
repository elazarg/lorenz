import Lorenz.ScalarBound

/-!
# Natural quantities compiled to unsigned scalar expressions

Every checked intermediate sum must fit in a word. Subtraction saturates
at zero. A cap remains visible to the scalar bound used by repeatWord.
-/
namespace Lorenz.Owner
open Scalar

inductive Quantity where
  | lit (n : Nat)
  | read (e : Expr)
  | plus (x y : Quantity)
  | minus (x y : Quantity)
  | larger (x y : Quantity)
  | clamp (x : Quantity) (k : Nat)
  | above (x y value : Quantity)
  deriving Repr

namespace Quantity

def eval (x : Quantity) (env : Env) : Nat :=
  match x with
  | .lit n => n
  | .read e => (e.eval env).toNat
  | .plus a b => a.eval env + b.eval env
  | .minus a b => a.eval env - b.eval env
  | .larger a b => Max.max (a.eval env) (b.eval env)
  | .clamp a k => min (a.eval env) k
  | .above a b v => if a.eval env ≤ b.eval env then 0 else v.eval env

def add : Quantity → Quantity → Quantity
  | .lit 0, y => y
  | x, .lit 0 => x
  | .lit a, .lit b => .lit (a + b)
  | x, y => .plus x y

def sub : Quantity → Quantity → Quantity
  | .lit 0, _ => .lit 0
  | x, .lit 0 => x
  | .lit a, .lit b => .lit (a - b)
  | x, y => .minus x y

def max : Quantity → Quantity → Quantity
  | .lit 0, y => y
  | x, .lit 0 => x
  | .lit a, .lit b => .lit (Max.max a b)
  | x, y => .larger x y

def cap : Quantity → Nat → Quantity
  | .lit a, k => .lit (min a k)
  | _, 0 => .lit 0
  | .clamp x k, j => .clamp x (min k j)
  | x, k => .clamp x k

def whenAbove : Quantity → Quantity → Quantity → Quantity
  | .lit 0, _, _ => .lit 0
  | _, _, .lit 0 => .lit 0
  | .lit a, .lit b, v => if a ≤ b then .lit 0 else v
  | a, b, v => .above a b v

/-- Compute the largest result and check all operands in a single pass. -/
private def bounds : Quantity → Nat × Bool
  | .lit n => (n, decide (n < 2^32))
  | .read _ => (largest, true)
  | .plus a b =>
    let x := bounds a
    let y := bounds b
    (x.1 + y.1, x.2 && y.2 && decide (x.1 + y.1 < 2^32))
  | .minus a b =>
    let x := bounds a
    (x.1, x.2 && (bounds b).2)
  | .larger a b =>
    let x := bounds a
    let y := bounds b
    (Max.max x.1 y.1, x.2 && y.2)
  | .clamp a k =>
    let x := bounds a
    (min x.1 k, x.2 && decide (k < 2^32))
  | .above a b v =>
    let x := bounds v
    (x.1, (bounds a).2 && (bounds b).2 && x.2)

def high (x : Quantity) : Nat := x.bounds.1
def safe (x : Quantity) : Bool := x.bounds.2

/-- Either form avoids unsigned underflow. Repeat the cheaper operand
so a long chain in either direction does not keep doubling its cost. -/
private def difference (x y : Expr) : Expr :=
  if x.cost ≤ y.cost then .bin .sub x (.bin .min x y)
  else .bin .sub (.bin .max x y) y

def emit : Quantity → Expr
  | .lit n => .lit (BitVec.ofNat 32 n)
  | .read e => e
  | .plus a b => .bin .add a.emit b.emit
  | .minus a b => difference a.emit b.emit
  | .larger a b => .bin .max a.emit b.emit
  | .clamp a k => .bin .min a.emit (.lit (BitVec.ofNat 32 k))
  | .above a b v => .select (.bin .le a.emit b.emit) (.lit 0) v.emit

@[simp] theorem eval_lit (n : Nat) (env : Env) :
    (lit n).eval env = n := rfl

@[simp] theorem eval_read (e : Expr) (env : Env) :
    (read e).eval env = (e.eval env).toNat := rfl

@[simp] theorem eval_add (a b : Quantity) (env : Env) :
    (a.add b).eval env = a.eval env + b.eval env := by
  unfold add
  split <;> simp [eval]

@[simp] theorem eval_sub (a b : Quantity) (env : Env) :
    (a.sub b).eval env = a.eval env - b.eval env := by
  unfold sub
  split <;> simp [eval]

@[simp] theorem eval_max (a b : Quantity) (env : Env) :
    (a.max b).eval env = Max.max (a.eval env) (b.eval env) := by
  unfold max
  split <;> simp [eval]

@[simp] theorem eval_cap (a : Quantity) (k : Nat) (env : Env) :
    (a.cap k).eval env = min (a.eval env) k := by
  unfold cap
  split <;> simp [eval, Nat.min_assoc]

@[simp] theorem eval_whenAbove (a b v : Quantity) (env : Env) :
    (a.whenAbove b v).eval env = if a.eval env ≤ b.eval env then 0 else v.eval env := by
  unfold whenAbove
  split <;> simp [eval]
  split <;> simp [*]

theorem eval_le (x : Quantity) (env : Env) : x.eval env ≤ x.high := by
  unfold high
  induction x with
  | lit => exact Nat.le_refl _
  | read => exact word_le _
  | plus _ _ ha hb => exact Nat.add_le_add ha hb
  | minus _ _ ha _ => exact Nat.le_trans (Nat.sub_le ..) ha
  | larger | clamp => simp only [eval, bounds]; omega
  | above _ _ _ _ _ hv =>
    rw [eval]
    split
    · exact Nat.zero_le _
    · exact hv

/-- A dynamic count still gives the target loop a static ceiling. -/
theorem emit_cap_le (a : Quantity) (k : Nat) : (a.cap k).emit.upper ≤ k := by
  have literal (n : Nat) : (Expr.lit (BitVec.ofNat 32 n)).upper ≤ n :=
    Nat.mod_le n (2^32)
  have clamp_le (x : Quantity) (n : Nat) : (x.clamp n).emit.upper ≤ n :=
    Nat.le_trans (Nat.min_le_right _ _) (literal n)
  unfold cap
  split
  · exact Nat.le_trans (literal _) (Nat.min_le_right ..)
  · exact Nat.le_refl _
  · exact Nat.le_trans (clamp_le _ _) (Nat.min_le_right ..)
  · exact clamp_le _ _

private theorem bin (op : Bin) (x y : Expr) (env : Env) :
    (Expr.bin op x y).eval env = op.eval (x.eval env) (y.eval env) := rfl

private theorem difference_ok (x y : Expr) (env : Env) :
    ((difference x y).eval env).toNat = (x.eval env).toNat - (y.eval env).toNat := by
  unfold difference
  split <;> simp only [bin, Bin.eval, BitVec.le_def] <;>
    split <;> rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))] <;> omega

private theorem above_ok (x y v : Expr) (env : Env) :
    ((Expr.select (.bin .le x y) (.lit 0) v).eval env).toNat =
      if (x.eval env).toNat ≤ (y.eval env).toNat then 0 else (v.eval env).toNat := by
  simp only [Expr.eval, Expr.run, Bin.eval, flag, decide_eq_true_eq, BitVec.le_def]
  split <;> simp [*]

theorem emit_ok {x : Quantity} (h : x.safe) (env : Env) :
    (x.emit.eval env).toNat = x.eval env := by
  induction x with
  | lit n =>
    change (BitVec.ofNat 32 n).toNat = n
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (of_decide_eq_true h)]
  | read => rfl
  | plus a b ia ib =>
    simp only [safe, bounds, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [emit, bin, Bin.eval, BitVec.toNat_add, ia h.1.1, ib h.1.2, eval]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
      (Nat.add_le_add (a.eval_le env) (b.eval_le env)) h.2)
  | minus a b ia ib =>
    simp only [safe, bounds, Bool.and_eq_true] at h
    rw [emit, difference_ok, ia h.1, ib h.2, eval]
  | larger a b ia ib =>
    simp only [safe, bounds, Bool.and_eq_true] at h
    simp only [emit, bin, Bin.eval, BitVec.le_def, eval]
    split <;> simp only [ia h.1, ib h.2] at * <;> omega
  | clamp a k ia =>
    simp only [safe, bounds, Bool.and_eq_true, decide_eq_true_eq] at h
    have lit : ((Expr.lit (BitVec.ofNat 32 k)).eval env).toNat = k := by
      change (BitVec.ofNat 32 k).toNat = k
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h.2]
    simp only [emit, bin, Bin.eval, BitVec.le_def, eval]
    split <;> simp only [ia h.1, lit] at * <;> omega
  | above a b v ia ib iv =>
    simp only [safe, bounds, Bool.and_eq_true] at h
    rw [emit, above_ok, ia h.1.1, ib h.1.2, iv h.2, eval]

end Quantity
end Lorenz.Owner
