import Lorenz.Plugin.Packed.Deployment

/-! Copy an offered list of byte-valued words into the next reader.
The old image beyond the initialized prefix remains arbitrary. -/
namespace Lorenz.Plugin.Packed
open Wasm (Word)

def stage (mem : Bytes) (xs : List Word) : Bytes := fun i =>
  match xs[i]? with
  | some x => UInt8.ofNat x.toNat
  | none => mem i

theorem stage_contains (mem : Bytes) (xs : List Word) (fits : ∀ x ∈ xs, x.toNat < 256) :
    Memory.Contains (expand (stage mem xs)) 0 xs := by
  intro i x h
  have small := fits x (List.mem_of_getElem? h)
  simp only [expand,stage,Nat.zero_add,h]
  apply BitVec.eq_of_toNat_eq
  change x.toNat % 256 % 2^32 = x.toNat
  rw [Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt x.isLt]

theorem stage_outside (mem : Bytes) (xs : List Word) {i : Nat} (outside : xs.length ≤ i) :
    stage mem xs i = mem i := by
  simp only [stage,List.getElem?_eq_none outside]

end Lorenz.Plugin.Packed
