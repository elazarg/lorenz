import Lorenz.ScalarExpr

/-!
# Canonical unsigned base-128 records

Each digit contributes seven low bits. Its high bit promises at least
one more digit. A multi-digit record therefore ends in a nonzero digit.
The reader keeps completed records even when the next one is invalid.
-/
namespace Lorenz.Library.Varint
open Scalar

/-- Emit the least significant digit first, continuing exactly when
the quotient is positive. -/
def digits (n : Nat) : List Word :=
  if n < 128 then [BitVec.ofNat 32 n]
  else BitVec.ofNat 32 (128 + n % 128) :: digits (n / 128)
termination_by n
decreasing_by omega

def encode (ys : List Word) : List Word := ys.flatMap fun w => digits w.toNat

/-- The fifth digit occupies only four bits of the word. -/
def invalid (scale x : Nat) : Bool :=
  decide (255 < x ∨ (scale = 268435456 ∧ 15 < x) ∨ (scale ≠ 1 ∧ x = 0))

def read (scale value : Nat) : List Word → List Word × Word
  | [] => ([], if scale = 1 then 1 else 0)
  | x :: xs =>
    if invalid scale x.toNat then ([],0)
    else
      let next := value + scale * (x.toNat % 128)
      if x.toNat < 128 then
        let rest := read 1 0 xs
        (BitVec.ofNat 32 next :: rest.1, rest.2)
      else read (scale * 128) next xs

def decode (xs : List Word) := read 1 0 xs

/-- The five possible place values of a group in a 32-bit record. -/
def Place (s : Nat) : Prop :=
  s = 1 ∨ s = 128 ∨ s = 16384 ∨ s = 2097152 ∨ s = 268435456

theorem Place.fits {s : Nat} (h : Place s) : s < 2^32 := by unfold Place at h; omega

theorem Place.next {s x : Nat} (h : Place s) (ok : invalid s x = false) (more : 128 ≤ x) :
    Place (s * 128) := by
  simp only [invalid,decide_eq_false_iff_not] at ok
  unfold Place at *
  omega

end Lorenz.Library.Varint
