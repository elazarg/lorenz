import Lorenz.Plugin.Plan
import Lorenz.Plugin.Price
import Lorenz.Stream.Rates

/-!
# Admission prices over individual reader lengths

Sums and products accumulate on the left. Compare the two unsigned
lengths of a zip before multiplying by any coefficient. A product
needs at most three stack slots, and summing the terms needs at most
four. Omit zero terms and the unit coefficient of a nonconstant
monomial before converting coefficients to machine words.
-/
namespace Lorenz.Plugin
open Wasm
open Lorenz.Stream (Factor Rates)

/-- A single reader keeps its original one-instruction load. Two
different readers need a comparison and one selected load. -/
private def factor (f : Factor) : Expr :=
  let a := Expr.get (lenSlot f.1)
  let b := Expr.get (lenSlot f.2)
  if f.1 = f.2 then a else .branch (.bin .lt a b) a b

private def factors (acc : Expr) : List Factor → Expr
  | [] => acc
  | f :: xs => factors (.bin .mul acc (factor f)) xs

private def scaled (xs : List Factor) (c : Nat) : Expr :=
  match xs, c with
  | f :: rest, 1 => factors (factor f) rest
  | _, _ => factors (.const (BitVec.ofNat 32 c)) xs

private def terms (acc : Option Expr) : Rates → Expr
  | [] => acc.getD (.const 0)
  | (xs,c) :: q =>
    if c = 0 then terms acc q else
    let term := scaled xs c
    let next := match acc with
      | none => term
      | some a => Expr.bin .add a term
    terms (some next) q

def rateExpr (q : Rates) : Expr := terms none q

private def lengthAt (w : Env) (i : Nat) := (w (lenSlot i)).toNat

private theorem factor_ok (w : Env) (f : Factor) :
    Price.Computes w (factor f) (Factor.eval (lengthAt w) f) := by
  by_cases same : f.1 = f.2
  · simp only [factor,Factor.eval,same,Nat.min_self]
    exact ⟨_,rfl,fun _ => rfl⟩
  simp only [factor,ite_eq_right same,Factor.eval,lengthAt]
  by_cases lt : w (lenSlot f.1) < w (lenSlot f.2)
  · refine ⟨w (lenSlot f.1),by simp [Expr.eval,Bin.apply,truth,lt],fun _ => ?_⟩
    exact (Nat.min_eq_left (Nat.le_of_lt (BitVec.lt_def.mp lt))).symm
  · refine ⟨w (lenSlot f.2),by simp [Expr.eval,Bin.apply,truth,lt],fun _ => ?_⟩
    exact (Nat.min_eq_right (Nat.le_of_not_lt (mt BitVec.lt_def.mpr lt))).symm

private theorem factors_ok (w : Env) (xs : List Factor) {acc : Expr} {v : Nat}
    (start : Price.Computes w acc v) :
    Price.Computes w (factors acc xs) (v * Rates.weight (lengthAt w) xs) := by
  induction xs generalizing acc v with
  | nil => simpa [factors,Rates.weight] using start
  | cons i xs ih =>
    simpa [factors,Rates.weight,Nat.mul_assoc] using ih (Price.mul start (factor_ok w i))

private theorem scaled_ok (w : Env) (xs : List Factor) (c : Nat) :
    Price.Computes w (scaled xs c) (Rates.weight (lengthAt w) xs * c) := by
  rw [Nat.mul_comm]
  unfold scaled
  split
  · rename_i i rest
    simpa [Rates.weight] using factors_ok w rest (factor_ok w i)
  · exact factors_ok w _ (Price.literal c)

private def partialSum (w : Env) (acc : Option Expr) (v : Nat) : Prop :=
  match acc with
  | none => v = 0
  | some e => Price.Computes w e v

private theorem terms_ok (w : Env) (q : Rates) {acc : Option Expr} {v : Nat}
    (start : partialSum w acc v) :
    Price.Computes w (terms acc q) (v + Rates.eval (lengthAt w) q) := by
  induction q generalizing acc v with
  | nil =>
    cases acc with
    | none =>
      change v = 0 at start
      subst v
      exact Price.literal 0
    | some e => exact start
  | cons pair q ih =>
    obtain ⟨xs,c⟩ := pair
    change Price.Computes w _ (v + (Rates.weight (lengthAt w) xs * c + Rates.eval (lengthAt w) q))
    simp only [terms]
    split
    · subst c
      rw [Nat.mul_zero,Nat.zero_add]
      exact ih start
    · rw [← Nat.add_assoc]
      apply ih
      have term := scaled_ok w xs c
      cases acc with
      | none =>
        change v = 0 at start
        rw [start,Nat.zero_add]
        exact term
      | some e => exact Price.add start term

/-- Exactness requires the final price to fit. Intermediate products may
overflow when a later reader has length zero. -/
theorem rateExpr_ok {q : Rates} (p : Plan) (w : Env) (ok : Rates.scoped p.readers q = true) :
    Price.Computes w (rateExpr q) (Rates.atLengths (p.lengths w) q) := by
  have agree : Rates.atLengths (p.lengths w) q = Rates.eval (lengthAt w) q := by
    apply Rates.eval_congr ok
    intro i hi
    have valid : i < (p.lengths w).length := by simpa [Plan.lengths] using hi
    rw [List.getElem?_eq_getElem valid]
    simp [Plan.lengths,lengthAt]
  rw [agree]
  simpa [rateExpr] using terms_ok w q (acc := none) (v := 0) rfl

private theorem factor_cost (f : Factor) :
    (factor f).cost.unary.Le ⟨2 * Factor.size f,2,1⟩ := by
  by_cases h : f.1 = f.2 <;>
    simp [factor,Factor.size,h,Expr.cost,Cost.unary,Cost.binary,Cost.branch,Cost.Le]

private theorem factors_cost (xs : List Factor) (acc : Expr) (n : Nat)
    (start : acc.cost.Le ⟨2*n+1,3,1⟩) :
    (factors acc xs).cost.Le ⟨2*(n+Rates.keySize xs)+1,3,1⟩ := by
  induction xs generalizing acc n with
  | nil => exact start
  | cons f xs ih =>
    rw [show n + Rates.keySize (f :: xs) = n + Factor.size f + Rates.keySize xs by
      simp [Rates.keySize,Nat.add_assoc]]
    apply ih
    have small := factor_cost f
    simp only [Expr.cost,Cost.binary,Cost.unary,Cost.Le] at start small ⊢
    omega

private theorem scaled_cost (xs : List Factor) (c : Nat) :
    (scaled xs c).cost.Le ⟨2*Rates.keySize xs+1,3,1⟩ := by
  unfold scaled
  split
  · rename_i f rest
    rw [show Rates.keySize (f :: rest) = Factor.size f + Rates.keySize rest by
      simp [Rates.keySize]]
    apply factors_cost
    have small := factor_cost f
    simp only [Cost.unary,Cost.Le] at small ⊢
    omega
  · simpa using factors_cost xs (.const (BitVec.ofNat 32 c)) 0 (by simp [Expr.cost,Cost.Le])

private theorem terms_cost (q : Rates) (acc : Option Expr) (n : Nat)
    (start : (acc.getD (.const 0)).cost.Le ⟨2*n+1,4,1⟩) :
    (terms acc q).cost.Le ⟨2*(q.foldl (fun k t => k + Rates.keySize t.1 + 1) n)+1,4,1⟩ := by
  induction q generalizing acc n with
  | nil => exact start
  | cons pair q ih =>
    obtain ⟨xs,c⟩ := pair
    simp only [terms,List.foldl_cons]
    split
    · apply ih
      simp only [Cost.Le] at *
      omega
    · apply ih
      have term := scaled_cost xs c
      cases acc <;> simp only [Option.getD_some,Expr.cost,Cost.binary,Cost.Le] at * <;> omega

/-- A plain factor costs a load and a multiplication. A minimum
costs at most five instructions plus the multiplication. Comparisons
finish before the next factor, so they can reuse the same label. -/
theorem rateExpr_cost (q : Rates) :
    (rateExpr q).cost.Le ⟨2 * Rates.size q + 1,4,1⟩ :=
  terms_cost q none 0 (by simp [Expr.cost,Cost.Le])

end Lorenz.Plugin
