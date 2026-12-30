import Std

namespace Lorenz.BitTest

/-- A nonzero mask consisting of its highest bit alone. -/
abbrev single (mask : BitVec w) : Prop :=
  mask ≠ 0 ∧ mask = BitVec.twoPow w mask.toNat.log2

/-- Equality to a one-bit mask and testing the masked word for nonzero
agree as conditions. The numeric results can differ. -/
theorem set_eq (x : BitVec w) {mask : BitVec w} (h : single mask) :
    (x &&& mask == mask) = (x &&& mask != 0) := by
  have bit := BitVec.and_twoPow x mask.toNat.log2
  rw [← h.2] at bit
  rw [bit]
  split <;> simp
  · exact h.1
  · exact Ne.symm h.1

end Lorenz.BitTest
