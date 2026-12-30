import Lorenz.Plugin.Plan
import Lorenz.Plugin.Price
import Lorenz.Stream.Rates

/-!
# Admission prices over individual reader lengths

Sums and products accumulate on the left. A product needs at most two
stack slots, and summing the terms needs at most three. Omit zero terms and
the unit coefficient of a nonconstant monomial. Those tests use natural
coefficients before conversion to machine words.
-/
namespace Lorenz.Plugin
open Wasm
open Lorenz.Stream (Rates)

private def factors (acc : Expr) : List Nat → Expr
  | [] => acc
  | i :: xs => factors (.bin .mul acc (.get (lenSlot i))) xs

private def scaled (xs : List Nat) (c : Nat) : Expr :=
  match xs, c with
  | i :: rest, 1 => factors (.get (lenSlot i)) rest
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

private theorem lengthAt_ok (w : Env) (i : Nat) :
    Price.Computes w (.get (lenSlot i)) (lengthAt w i) := ⟨_,rfl,fun _ => rfl⟩

private theorem factors_ok (w : Env) (xs : List Nat) {acc : Expr} {v : Nat}
    (start : Price.Computes w acc v) :
    Price.Computes w (factors acc xs) (v * Rates.weight (lengthAt w) xs) := by
  induction xs generalizing acc v with
  | nil => simpa [factors,Rates.weight] using start
  | cons i xs ih =>
    simpa [factors,Rates.weight,Nat.mul_assoc] using ih (Price.mul start (lengthAt_ok w i))

private theorem scaled_ok (w : Env) (xs : List Nat) (c : Nat) :
    Price.Computes w (scaled xs c) (Rates.weight (lengthAt w) xs * c) := by
  rw [Nat.mul_comm]
  unfold scaled
  split
  · rename_i i rest
    simpa [Rates.weight] using factors_ok w rest (lengthAt_ok w i)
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

private theorem factors_cost (xs : List Nat) (acc : Expr) (n : Nat)
    (start : acc.cost.Le ⟨2*n+1,2,0⟩) :
    (factors acc xs).cost.Le ⟨2*(n+xs.length)+1,2,0⟩ := by
  induction xs generalizing acc n with
  | nil => exact start
  | cons i xs ih =>
    rw [show n + (i :: xs).length = n+1+xs.length by simp; omega]
    apply ih
    simp only [Expr.cost,Cost.binary,Cost.Le] at *
    omega

private theorem scaled_cost (xs : List Nat) (c : Nat) :
    (scaled xs c).cost.Le ⟨2*xs.length+1,2,0⟩ := by
  unfold scaled
  split
  · rename_i i rest
    rw [List.length_cons,Nat.add_comm rest.length]
    exact factors_cost rest _ 1 (by simp [Expr.cost,Cost.Le])
  · simpa using factors_cost xs (.const (BitVec.ofNat 32 c)) 0 (by simp [Expr.cost,Cost.Le])

private theorem terms_cost (q : Rates) (acc : Option Expr) (n : Nat)
    (start : (acc.getD (.const 0)).cost.Le ⟨2*n+1,3,0⟩) :
    (terms acc q).cost.Le ⟨2*(q.foldl (fun k t => k + t.1.length + 1) n)+1,3,0⟩ := by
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

/-- Each coefficient or reader index contributes at most a leaf and a
binary operation. Even the empty price leaves one word on the stack. -/
theorem rateExpr_cost (q : Rates) :
    (rateExpr q).cost.Le ⟨2 * Rates.size q + 1,3,0⟩ :=
  terms_cost q none 0 (by simp [Expr.cost,Cost.Le])

end Lorenz.Plugin
