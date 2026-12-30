/-! A typed, read-only host operation on a bounded list of records.
Indices are word positions in each record, starting at zero. -/
namespace Lorenz.Plugin.Lookup

structure Spec where
  name : String
  stride : Nat
  key : Nat
  slot : Nat
  limit : Nat
  read : key < stride
  write : slot < stride
  fits : stride ≤ 2^30
  bounded : limit ≤ 2^30
  deriving Repr, DecidableEq

theorem Spec.positive (s : Spec) : 0 < s.stride := Nat.zero_lt_of_lt s.read

/-- Check the whole shape before making the first call. -/
def Spec.valid (s : Spec) (n : Nat) : Prop :=
  n % s.stride = 0 ∧ n / s.stride ≤ s.limit

instance (s : Spec) (n : Nat) : Decidable (s.valid n) := by unfold Spec.valid; infer_instance

end Lorenz.Plugin.Lookup
