import Lorenz.Wasm.Machine
import Lorenz.Loan.Bound

/-!
# Pricing a word's bit length

A comparison with 2^k decides whether the length needs at most k bits.
Five balanced comparisons distinguish the 32 positive bit lengths.
The first leaf reads the length itself, which is correct for both 0 and 1.
-/
namespace Lorenz.Plugin
open Wasm

private theorem bits_le (n k : Nat) : Loan.bits n ≤ k ↔ n < 2^k := by
  by_cases z : n = 0
  · subst n
    simp [Loan.bits,Nat.two_pow_pos]
  · rw [Loan.bits,ite_eq_right z]
    have threshold : k ≤ n.log2 ↔ 2^k ≤ n := Nat.le_log2 z
    omega

private def splitAt (k : Nat) (low high : Expr) : Expr :=
  .branch (.bin .lt (.get 0) (.const (BitVec.ofNat 32 (2^k)))) low high

private theorem splitAt_eval (w : Env) (k : Nat) (fits : k < 32) (low high : Expr) :
    (splitAt k low high).eval w =
      if Loan.bits (w 0).toNat ≤ k then low.eval w else high.eval w := by
  have cmp : w 0 < BitVec.ofNat 32 (2^k) ↔ Loan.bits (w 0).toNat ≤ k := by
    rw [BitVec.lt_def,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) fits),bits_le]
  by_cases h : Loan.bits (w 0).toNat ≤ k <;>
    simp [splitAt,Expr.eval,Bin.apply,truth,cmp,h]

private def tree : Nat → Nat → Expr
  | 0, base => if base = 0 then .get 0 else .const (BitVec.ofNat 32 (base+1))
  | d+1, base =>
    let pivot := base + 2^d
    splitAt pivot (tree d base) (tree d pivot)

private theorem tree_eval (w : Env) (d base : Nat) (fits : base + 2^d ≤ 32)
    (lower : base = 0 ∨ base < Loan.bits (w 0).toNat)
    (upper : Loan.bits (w 0).toNat ≤ base + 2^d) :
    (tree d base).eval w = some (BitVec.ofNat 32 (Loan.bits (w 0).toNat)) := by
  induction d generalizing base with
  | zero =>
    rw [Nat.pow_zero] at upper
    rw [tree]
    split
    · subst base
      have small := (bits_le _ 1).mp upper
      have eq : Loan.bits (w 0).toNat = (w 0).toNat := by
        have cases : (w 0).toNat = 0 ∨ (w 0).toNat = 1 := by omega
        rcases cases with h | h <;> rw [h] <;> decide
      simp [Expr.eval,eq]
    · have eq : Loan.bits (w 0).toNat = base + 1 := by omega
      rw [eq]
      rfl
  | succ d ih =>
    rw [Nat.pow_succ] at fits upper
    have pos := Nat.two_pow_pos d
    rw [tree,splitAt_eval _ _ (by omega)]
    split
    · exact ih _ (by omega) lower (by assumption)
    · exact ih _ (by omega) (.inr (by omega)) (by omega)

def bitLength : Expr := tree 5 0

theorem bitLength_eval (w : Wasm.Env) :
    bitLength.eval w = some (BitVec.ofNat 32 (Loan.Bound.depth.eval (w 0).toNat)) :=
  tree_eval w 5 0 (by decide) (.inl rfl) ((bits_le _ 32).mpr (w 0).isLt)

theorem bitLength_cost : bitLength.cost = ⟨21,2,5⟩ := by decide

private theorem tree_spent (w : Env) (d base : Nat) :
    (tree d base).spent w = ⟨4*d+1,if d = 0 then 1 else 2,d⟩ := by
  induction d generalizing base with
  | zero => rw [tree]; split <;> rfl
  | succ d ih =>
    rw [tree]
    simp [splitAt,Expr.spent,Cost.enter,Cost.binary,ih]
    split <;> omega

theorem bitLength_spent (w : Env) : bitLength.spent w = bitLength.cost := by
  rw [bitLength_cost,bitLength,tree_spent]
  rfl

end Lorenz.Plugin
