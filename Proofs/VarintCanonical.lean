import Proofs.VarintModel

/-!
# Exact domain of the unsigned decoder

The pending digits store the low part of the next result. At each
continuation the quotient still to come must be strictly positive.
This proves that the only accepted strings are canonical encodings.
-/
namespace Lorenz.Library.Varint
open Scalar

private theorem advance {s v : Nat} (low : v < s) (x : Nat) :
    v + s * (x % 128) < s * 128 := by
  have h := Nat.mul_le_mul_left s (show x % 128 + 1 ≤ 128 by omega)
  rw [Nat.mul_add,Nat.mul_one] at h
  omega

private theorem split_value (s v n : Nat) :
    v + s * (n % 128) + s * 128 * (n / 128) = v + s * n := by
  rw [Nat.add_assoc,Nat.mul_assoc,← Nat.mul_add,Nat.mod_add_div]

private theorem read_digits (n s v : Nat) (low : v < s) (canonical : s = 1 ∨ 0 < n)
    (fits : v + s * n < 2^32) (tail : List Word) :
    read s v (digits n ++ tail) =
      (BitVec.ofNat 32 (v + s * n) :: (decode tail).1, (decode tail).2) := by
  induction n using Nat.strongRecOn generalizing s v with
  | ind n ih =>
    have last : s = 268435456 → n < 16 := by intro eq; subst s; omega
    rw [digits]
    split
    · rename_i stop
      have valid : invalid s n = false := by rw [invalid,decide_eq_false_iff_not]; omega
      simp [read,decode,Nat.mod_eq_of_lt (show n < 2^32 by omega),valid,stop,Nat.mod_eq_of_lt stop]
    · rename_i more
      have valid : invalid s (128 + n % 128) = false := by
        rw [invalid,decide_eq_false_iff_not]; omega
      have bound := split_value s v n
      have rest := ih (n / 128) (by omega) _ _ (advance low n) (.inr (by omega)) (bound ▸ fits)
      simp only [List.cons_append,read,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show 128 + n % 128 < 2^32
        by omega),valid,Bool.false_eq_true,ite_false,ite_eq_right (show ¬ 128 + n % 128 < 128 by omega)]
      rw [show (128 + n % 128) % 128 = n % 128 by omega,rest,bound]

/-- A canonical prefix decodes completely even before a malformed tail. -/
theorem decode_append (ys tail : List Word) :
    decode (encode ys ++ tail) = (ys ++ (decode tail).1,(decode tail).2) := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    change read 1 0 ((digits y.toNat ++ encode ys) ++ tail) = _
    have fits : 0 + 1 * y.toNat < 2^32 := by simpa using y.isLt
    rw [List.append_assoc,read_digits _ _ _ (by decide) (.inl rfl) fits,ih]
    simp

theorem decode_encode (ys : List Word) : decode (encode ys) = (ys,1) := by
  simpa [show decode [] = ([],1) from rfl] using decode_append ys []

/-- Every complete encoded batch can be staged in a byte reader. -/
theorem encode_bytes (ys : List Word) : ∀ x ∈ encode ys, x.toNat < 256 := by
  have small (n : Nat) : ∀ x ∈ digits n, x.toNat < 256 := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rw [digits]
      split
      · simp; omega
      · rw [List.forall_mem_cons]
        exact ⟨by rw [BitVec.toNat_ofNat]; omega,ih _ (by omega)⟩
  intro x hx
  obtain ⟨y,_,h⟩ := List.mem_flatMap.mp hx
  exact small y.toNat x h

/-- At a record boundary the whole remaining string is an encoding.
Inside a record its first number must complete the pending word. -/
private def Remaining (s v : Nat) (xs ys : List Word) : Prop :=
  if s = 1 then xs = encode ys else
    ∃ n zs, 0 < n ∧ v + s * n < 2^32 ∧ xs = digits n ++ encode zs ∧
      ys = BitVec.ofNat 32 (v + s * n) :: zs

private theorem record {s v n : Nat} (low : v < s) (canonical : s = 1 ∨ 0 < n)
    (fits : v + s * n < 2^32) (ys : List Word) :
    Remaining s v (digits n ++ encode ys) (BitVec.ofNat 32 (v + s * n) :: ys) := by
  unfold Remaining
  split
  · rename_i start
    have zero : v = 0 := by omega
    simp [start,zero] at fits
    simp [encode,start,zero,Nat.mod_eq_of_lt fits]
  · exact ⟨n,ys,canonical.resolve_left (by assumption),fits,rfl,rfl⟩

private theorem leading (x : Word) (n : Nat) (pos : 0 < n)
    (small : x.toNat ≤ 255) (more : 128 ≤ x.toNat) :
    digits (x.toNat % 128 + 128 * n) = x :: digits n := by
  rw [digits,ite_eq_right (by omega), show (x.toNat % 128 + 128*n) % 128 = x.toNat % 128 by omega,
    show 128 + x.toNat % 128 = x.toNat by omega,
    show (x.toNat % 128 + 128*n) / 128 = n by omega,BitVec.ofNat_toNat,BitVec.setWidth_eq]

private theorem read_sound (xs : List Word) (s v : Nat) (place : Place s) (low : v < s)
    (ok : (read s v xs).2 = 1) : Remaining s v xs (read s v xs).1 := by
  induction xs generalizing s v with
  | nil =>
    by_cases h : s = 1
    · simp [Remaining,h,read,encode]
    · simp [read,h] at ok
  | cons x xs ih =>
    cases valid : invalid s x.toNat with
    | true => simp [read,valid] at ok
    | false =>
      have good := decide_eq_false_iff_not.mp valid
      simp only [read,valid,Bool.false_eq_true,ite_false] at ok ⊢
      by_cases stop : x.toNat < 128
      · simp only [stop,ite_true,Nat.mod_eq_of_lt stop] at ok ⊢
        have tail : xs = encode (read 1 0 xs).1 := ih 1 0 (.inl rfl) (by decide) ok
        have fits : v + s * x.toNat < 2^32 := by
          rcases place with rfl|rfl|rfl|rfl|rfl <;> omega
        have h := record low (by omega) fits (read 1 0 xs).1
        rw [digits,ite_eq_left stop,BitVec.ofNat_toNat,BitVec.setWidth_eq,← tail] at h
        exact h
      · simp only [ite_eq_right stop] at ok ⊢
        have h := ih _ _ (place.next valid (by omega)) (advance low x.toNat) ok
        rw [Remaining,ite_eq_right (by omega)] at h
        obtain ⟨n,zs,pos,fits,rest,out⟩ := h
        have total : v + s * (x.toNat % 128) + s * 128 * n =
            v + s * (x.toNat % 128 + 128 * n) := by rw [Nat.add_assoc,Nat.mul_assoc,← Nat.mul_add]
        rw [total] at fits out
        have done := record low (.inr (by omega)) fits zs
        rw [leading x n pos (by omega) (by omega),List.cons_append,← rest,← out] at done
        exact done

theorem decode_ok (xs : List Word) :
    (decode xs).2 = 0 ∨ xs = encode (decode xs).1 := by
  have binary (ys : List Word) (s v : Nat) : (read s v ys).2 = 0 ∨ (read s v ys).2 = 1 := by
    induction ys generalizing s v with
    | nil => simp only [read]; split <;> simp
    | cons x ys ih =>
      rw [read]
      split
      · exact .inl rfl
      · dsimp only; split <;> exact ih _ _
  exact (binary xs 1 0).imp_right (read_sound xs 1 0 (.inl rfl) (by decide))

theorem decode_iff (xs ys : List Word) : decode xs = (ys,1) ↔ xs = encode ys := by
  constructor
  · intro h
    simpa [h] using decode_ok xs
  · rintro rfl
    exact decode_encode ys

end Lorenz.Library.Varint
