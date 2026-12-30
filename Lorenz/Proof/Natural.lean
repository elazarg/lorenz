import Lorenz.ScalarBound

/-!
# Reading word prices as natural numbers

A source helper normally wraps its arithmetic. Reuse the scalar bounds
to rule out wrapping in its pricing formula, including both arms of a
conditional. The comparison cases preserve the natural condition, so
the projected expression can be compared directly to a request budget.
-/
namespace Lorenz.Scalar.Term
open Bin

variable (cap : Nat → Nat)

private def high : Term Nat → Nat
  | .lit w => w.toNat
  | .var i => cap i
  | .bin op x y => op.upper (high x) (high y)
  | .select _ x y => Nat.max (high x) (high y)
  | .unary _ _ => largest

private theorem high_ok {env : Nat → Word} (bound : ∀ i, (env i).toNat ≤ cap i) (t : Term Nat) :
    (t.eval env).toNat ≤ high cap t := by
  induction t with
  | lit _ => exact Nat.le_refl _
  | var i => exact bound i
  | bin op _ _ x y => exact op.bound _ _ x y
  | select _ _ _ _ x y =>
    simp only [eval,high]
    split
    · exact Nat.le_trans x (Nat.le_max_left ..)
    · exact Nat.le_trans y (Nat.le_max_right ..)
  | unary _ _ _ => exact word_le _

private def low : Term Nat → Nat
  | .lit w => w.toNat
  | _ => 0

private theorem low_ok (env : Nat → Word) (t : Term Nat) :
    low t ≤ (t.eval env).toNat := by cases t <;> simp [eval,low]

/- A saturated debit uses its own balance as an upper bound. Interval
bounds alone lose that relationship as soon as the balance varies. -/
private def clamped (x : Term Nat) : Term Nat → Bool
  | .bin .min a b => decide (x = a ∨ x = b)
  | _ => false

private theorem clamp_le {x y : Term Nat} (h : clamped x y) (args : Nat → Word) :
    (y.eval args).toNat ≤ (x.eval args).toNat := by
  cases y <;> try contradiction
  case bin op a b =>
    cases op <;> try contradiction
    have e : x = a ∨ x = b := of_decide_eq_true h
    simp only [eval,Bin.eval,BitVec.le_def]
    rcases e with rfl | rfl <;> split <;> omega

private def safe (op : Bin) (x y : Term Nat) : Bool :=
  match op with
  | .add => high cap x + high cap y < 2^32
  | .mul => high cap x * high cap y < 2^32
  | .sub => decide (high cap y ≤ low x) || clamped x y
  | .div | .min | .max | .eq | .le => true
  | _ => false

def naturalPrice : Term Nat → Bool
  | .lit _ | .var _ => true
  | .bin op x y => naturalPrice x && naturalPrice y && safe cap op x y
  | .select c x y => naturalPrice c && naturalPrice x && naturalPrice y
  | _ => false

/-- Keep a comparison as a proposition when it feeds a select. -/
structure Natural where
  value : Nat
  choose : Nat → Nat → Nat
  cond : ∀ x y, choose x y = if value = 0 then y else x

def number (n : Nat) : Natural := ⟨n,fun x y => if n = 0 then y else x,fun _ _ => rfl⟩

def test (p : Prop) [Decidable p] : Natural :=
  ⟨if p then 1 else 0, fun x y => if p then x else y, by intros; split <;> simp⟩

private def binary (op : Bin) (x y : Nat) : Natural :=
  match op with
  | .add => number (x+y)
  | .mul => number (x*y)
  | .sub => number (x-y)
  | .div => number (x/y)
  | .min => number (Nat.min x y)
  | .max => number (Nat.max x y)
  | .eq => test (x = y)
  | .le => test (x ≤ y)
  | _ => number 0

def natural (args : Nat → Nat) : Term Nat → Natural
  | .lit w => number w.toNat
  | .var i => number (args i)
  | .bin op x y => binary op (natural args x).value (natural args y).value
  | .select c x y => number ((natural args c).choose (natural args x).value (natural args y).value)
  | _ => number 0

variable {cap} {env : Nat → Word} (bound : ∀ i, (env i).toNat ≤ cap i)
include bound

private theorem binary_ok {op : Bin} {x y : Term Nat} (h : safe cap op x y) :
    (op.eval (x.eval env) (y.eval env)).toNat =
      (binary op (x.eval env).toNat (y.eval env).toNat).value := by
  have hx := high_ok cap bound x
  have hy := high_ok cap bound y
  cases op <;> simp [safe] at h
  case add => exact (BitVec.toNat_add ..).trans (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add hx hy) h))
  case mul => exact (BitVec.toNat_mul ..).trans (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul hx hy) h))
  case sub =>
    apply BitVec.toNat_sub_of_le
    apply BitVec.le_def.mpr
    exact h.elim (fun le => Nat.le_trans hy (Nat.le_trans le (low_ok env x))) (fun eq => clamp_le eq env)
  case div => exact BitVec.toNat_udiv
  case min => simp only [Bin.eval,BitVec.le_def,binary,number,Nat.min_def]; split <;> rfl
  case max => simp only [Bin.eval,BitVec.le_def,binary,number,Nat.max_def]; split <;> rfl
  case eq => simp [Bin.eval,binary,test,flag,BitVec.toNat_eq]; split <;> rfl
  case le => simp [Bin.eval,binary,test,flag,BitVec.le_def]; split <;> rfl

theorem natural_eq {t : Term Nat} (ok : naturalPrice cap t) :
    (t.eval env).toNat = (natural (fun i => (env i).toNat) t).value := by
  induction t with
  | lit _ | var _ => rfl
  | unary _ _ _ => contradiction
  | bin op x y a b =>
    simp only [naturalPrice,Bool.and_eq_true] at ok
    simp only [eval,natural,binary_ok bound ok.2,a ok.1.1,b ok.1.2]
  | select c x y a b d =>
    simp only [naturalPrice,Bool.and_eq_true] at ok
    simp only [eval,natural,number,Natural.cond,← a ok.1.1,bne_iff_ne,ne_eq,BitVec.toNat_eq,
      show (0 : Word).toNat = 0 by rfl]
    split
    · exact b ok.1.2
    · rw [ite_eq_left (show (eval env c).toNat = 0 by omega)]
      exact d ok.2

end Lorenz.Scalar.Term
