import Lorenz.Wasm.Machine

/-!
# Machine arithmetic for input prices

A gate must return the exact natural answer when it fits. Every
subexpression must execute, but an unrepresentable factor can still
occur inside a product with a zero factor.
-/
namespace Lorenz.Plugin.Price
open Wasm

def Computes (w : Env) (e : Expr) (n : Nat) : Prop :=
  ∃ v, e.eval w = some v ∧ (n < 2^32 → v.toNat = n)

variable {w : Env} {a b : Expr} {x y : Nat}

theorem literal (n : Nat) : Computes w (.const (BitVec.ofNat 32 n)) n :=
  ⟨_,rfl,fun fits => by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits]⟩

theorem add (left : Computes w a x) (right : Computes w b y) :
    Computes w (.bin .add a b) (x+y) := by
  obtain ⟨u,hu,eu⟩ := left
  obtain ⟨v,hv,ev⟩ := right
  refine ⟨u+v,by simp [Expr.eval,hu,hv,Bin.apply],fun fits => ?_⟩
  rw [BitVec.toNat_add,eu (by omega),ev (by omega),Nat.mod_eq_of_lt fits]

theorem mul (left : Computes w a x) (right : Computes w b y) :
    Computes w (.bin .mul a b) (x*y) := by
  obtain ⟨u,hu,eu⟩ := left
  obtain ⟨v,hv,ev⟩ := right
  refine ⟨u*v,by simp [Expr.eval,hu,hv,Bin.apply],fun fits => ?_⟩
  rw [BitVec.toNat_mul]
  by_cases zx : x = 0
  · simp [eu (by omega),zx]
  by_cases zy : y = 0
  · simp [ev (by omega),zy]
  have hx := Nat.le_mul_of_pos_right x (Nat.pos_of_ne_zero zy)
  have hy := Nat.le_mul_of_pos_left y (Nat.pos_of_ne_zero zx)
  rw [eu (Nat.lt_of_le_of_lt hx fits),ev (Nat.lt_of_le_of_lt hy fits),Nat.mod_eq_of_lt fits]

/-- An all-length proof of dominance removes the losing arm entirely.
The case `cut = 1` needs just the length word as a condition. -/
def threshold (cut : Nat) (early late : Expr) : Expr :=
  if cut = 0 then late
  else if 2^32 ≤ cut then early
  else if cut = 1 then .branch (.get 0) late early
  else .branch (.bin .lt (.get 0) (.const (BitVec.ofNat 32 cut))) early late

theorem threshold_ok (cut : Nat) (left : Computes w a x) (right : Computes w b y) :
    Computes w (threshold cut a b) (if (w 0).toNat < cut then x else y) := by
  unfold threshold
  by_cases zero : cut = 0
  · simpa [zero] using right
  rw [ite_eq_right zero]
  by_cases high : 2^32 ≤ cut
  · rw [ite_eq_left high,ite_eq_left (Nat.lt_of_lt_of_le (w 0).isLt high)]
    exact left
  rw [ite_eq_right high]
  by_cases one : cut = 1
  · rw [ite_eq_left one,one]
    by_cases z : w 0 = 0#32
    · simpa [Computes,Expr.eval,z] using left
    have pos : 0 < (w 0).toNat := by
      have h : (w 0).toNat ≠ 0 := fun eq => z (BitVec.eq_of_toNat_eq eq)
      omega
    simpa [Computes,Expr.eval,z,Nat.not_lt.mpr pos] using right
  rw [ite_eq_right one]
  have repr := Nat.mod_eq_of_lt (Nat.lt_of_not_le high)
  by_cases small : (w 0).toNat < cut
  · simpa [Computes,Expr.eval,Bin.apply,truth,BitVec.lt_def,repr,small] using left
  simpa [Computes,Expr.eval,Bin.apply,truth,BitVec.lt_def,repr,small] using right

/-- If no single crossover is established, compare the two actual prices. -/
def larger (a b : Expr) : Expr := .branch (.bin .lt a b) b a

theorem larger_ok (left : Computes w a x) (right : Computes w b y) :
    Computes w (larger a b) (max x y) := by
  obtain ⟨u,hu,eu⟩ := left
  obtain ⟨v,hv,ev⟩ := right
  by_cases lt : u < v
  · refine ⟨v,by simp [larger,Expr.eval,Bin.apply,hu,hv,truth,lt],fun fits => ?_⟩
    rw [BitVec.lt_def,eu (by omega),ev (by omega)] at lt
    rw [ev (by omega),Nat.max_eq_right (Nat.le_of_lt lt)]
  refine ⟨u,by simp [larger,Expr.eval,Bin.apply,hu,hv,truth,lt],fun fits => ?_⟩
  rw [BitVec.lt_def,eu (by omega),ev (by omega)] at lt
  rw [eu (by omega),Nat.max_eq_left (Nat.le_of_not_lt lt)]

end Lorenz.Plugin.Price
