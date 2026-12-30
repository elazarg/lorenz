import Lorenz.Plugin.ExitCost
import Lorenz.Plugin.GateEnv

/-!
# Reader bounds for the metered pass

A length in the ABI is an upper bound even when the supplied length
is a conservative estimate for an intermediate. Keep arbitrary-state
bounds independent of the ABI and refine them at a known entry point.
-/
namespace Lorenz.Plugin
open Wasm

namespace Ranges

/-- The first length or the zero default is always present. Later lengths
are known only up to the supplied reader count. Grants, word arguments
and all other local values are unconstrained. -/
def inputs (count : Nat) (len : Nat → Nat) : Domain
  | 0 => .upper (len 0)
  | 1 | 2 | 3 | 4 => .any
  | i+5 => if i+1 < count then .upper (len (i+1)) else .any

theorem initial_models (rs : Stream.Readers) (args : List Word) (steps cells frames calls : Word)
    {count : Nat} {len : Nat → Nat} (known : count ≤ rs.length)
    (le : ∀ i, (Stream.readAt rs i).length ≤ len i) :
    (inputs count len).Models (initial rs args steps cells frames calls).env := by
  rw [initial_env]
  have length (i : Nat) (hi : i < (sizes rs).length) :
      (Scalar.values (arguments (sizes rs) args steps cells frames calls)
        (lenSlot i)).toNat ≤ len i := by
    rw [lengthArgument _ _ _ _ _ _ _ hi, BitVec.toNat_ofNat]
    refine Nat.le_trans (Nat.mod_le _ _) ?_
    have mem : i < rs.length := by simpa using hi
    simpa [Stream.readAt,sizes,List.getElem?_eq_getElem mem] using le i
  intro j
  match j with
  | 0 =>
    apply Range.upper_ok
    cases rs with
    | nil => exact Nat.zero_le _
    | cons => exact length 0 (by simp)
  | 1 | 2 | 3 | 4 => exact Range.any_ok _
  | i+5 =>
    rw [inputs]
    split
    · rename_i h
      rw [Nat.add_comm i 5]
      exact Range.upper_ok (length (i+1) (by rw [sizes_length]; omega))
    · exact Range.any_ok _

end Ranges

namespace Code

def withInputs (p : Code) (count : Nat) (len : Nat → Nat) (c : Cost) :=
  p.withRanges len (Ranges.inputs count len) c

theorem withInputs_le (p : Code) (count : Nat) (len : Nat → Nat) (c : Cost) :
    (p.withInputs count len c).Le c := p.withRanges_le ..

variable (p : Code) (rs : Stream.Readers) (args : List Word) (steps cells frames calls : Word)
  {count : Nat} {n : Nat}

theorem spent_le_withInputs {len : Nat → Nat} {c : Cost}
    (basic : (p.spent rs (initial rs args steps cells frames calls)).Le c)
    (known : count ≤ rs.length) (le : ∀ i, (Stream.readAt rs i).length ≤ len i) :
    (p.spent rs (initial rs args steps cells frames calls)).Le (p.withInputs count len c) :=
  p.spent_le_withRanges rs _ basic le (Ranges.initial_models rs args steps cells frames calls known le)

/-- Any call places the first length at slot zero. Only use additional
lengths when their positions are known to precede the word arguments. -/
def inputCeiling (n count : Nat) : Cost :=
  let len := fun _ : Nat => n
  let base := p.withInputs 0 len (p.cost n)
  if count ≤ 1 then base else p.withInputs count len base

theorem inputCeiling_le (n count : Nat) : (p.inputCeiling n count).Le (p.inputCeiling n 0) := by
  unfold inputCeiling
  dsimp only
  split
  · exact .refl _
  · exact p.withInputs_le ..

theorem spent_le_inputCeiling (known : count ≤ rs.length) (le : span (sizes rs) ≤ n) :
    (p.spent rs (initial rs args steps cells frames calls)).Le (p.inputCeiling n count) := by
  have lengths (i : Nat) := Nat.le_trans (Stream.length_readAt rs i _ (bounded rs)) le
  have base := p.spent_le_withInputs rs args steps cells frames calls (p.spent_le rs _ le)
    (Nat.zero_le _) lengths
  unfold inputCeiling
  dsimp only
  split
  · exact base
  · exact p.spent_le_withInputs rs args steps cells frames calls base known lengths

end Code
end Lorenz.Plugin
