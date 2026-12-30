import Lorenz.Plugin.Packing
import Lorenz.Plugin.Machine
import Lorenz.Plugin.Deployment

/-!
# Byte addresses of logical word cells

The word machine shifts its i32 index before adding a static offset.
The shift discards the top two bits. Masking those same bits gives
the packed address even when a caller supplied a wrapping index.
Rounding up to whole byte pages may add unused storage at the end.
-/
namespace Lorenz.Plugin.Packed
open Wasm (Word)

def byteAddress (base : Nat) (i : Word) : Nat :=
  (i &&& 1073741823).toNat + base

/-- A single unsigned byte load or store checks the physical page bound. -/
def physicalIndex (p : Plan) (base : Nat) (i : Word) : Option Nat :=
  let addr := byteAddress base i
  if addr < Packing.bytes.pages p * 65536 then some addr else none

/-- Restrict the physical result to the logical allocation. The last
physical page may have padding that the word machine cannot reach. -/
def index (p : Plan) (base : Nat) (i : Word) : Option Nat := do
  let j ← physicalIndex p base i
  if j < p.pages * 16384 then some j else none

theorem pages_bounds (p : Plan) :
    p.pages * 16384 ≤ Packing.bytes.pages p * 65536 ∧
    Packing.bytes.pages p * 65536 < p.pages * 16384 + 65536 := by
  simp only [Packing.pages]
  omega

theorem pages_valid {p : Plan} (positive : 0 < p.pages) (bounded : p.pages ≤ 65536) :
    0 < Packing.bytes.pages p ∧ Packing.bytes.pages p ≤ 16384 := by
  have := pages_bounds p
  omega

theorem shift_mask (i : Word) :
    (i <<< 2).toNat = 4 * (i &&& 1073741823).toNat := by
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_and]
  change i.toNat * 4 % (2^30 * 4) = 4 * (i.toNat &&& (2^30-1))
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mul_mod_mul_right,Nat.mul_comm]

theorem address_scale (base : Nat) (i : Word) :
    Memory.byteAddress base i = 4 * byteAddress base i := by
  rw [Memory.byteAddress,shift_mask,byteAddress,Nat.mul_add]

/-- Agreement includes failure on padding and applies to every i32 index. -/
theorem index_eq (p : Plan) (base : Nat) (i : Word) :
    Memory.index p.pages base i = index p base i := by
  have room := (pages_bounds p).1
  simp only [Memory.index,address_scale,Nat.mul_div_cancel_left _ (by decide : 0 < 4),
    index,physicalIndex,bind]
  split
  · rename_i valid
    rw [ite_eq_left (by omega)]
    simp only [Option.bind_some,ite_eq_left (by omega : byteAddress base i < p.pages * 16384)]
  · rename_i invalid
    split
    · simp only [Option.bind_some,ite_eq_right (by omega : ¬ byteAddress base i < p.pages * 16384)]
    · rfl

/-- Both the static offset and the effective address fit the i32 ABI.
The byte lies inside the original allocation. Reader initialization
and permission to store are checked separately by the access mask. -/
structure Address (p : Plan) (base : Nat) (i : Word) (j : Nat) : Prop where
  offset : base < 2^32
  exactByte : byteAddress base i = j
  logical : j < p.pages * 16384
  capacity : j < Packing.bytes.pages p * 65536
  lastByte : j < 2^32

variable {p : Plan} {base j : Nat} {i : Word}

theorem address_of_index (pagesOK : p.pages ≤ 65536)
    (hit : Memory.index p.pages base i = some j) : Address p base i j := by
  simp only [Memory.index,address_scale,Nat.mul_div_cancel_left _ (by decide : 0 < 4)] at hit
  split at hit
  · cases hit
    have room := (pages_bounds p).1
    have lower : base ≤ byteAddress base i := Nat.le_add_left ..
    exact ⟨by omega,rfl,by omega,by omega,by omega⟩
  · contradiction

/-- An in-range index cannot lose bits in the mask. -/
theorem mask_exact (pagesOK : p.pages ≤ 65536)
    (room : base + i.toNat < p.pages * 16384) : i &&& 1073741823 = i := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  exact (Nat.and_two_pow_sub_one_eq_mod i.toNat 30).trans (Nat.mod_eq_of_lt (by omega))

theorem address_exact (pagesOK : p.pages ≤ 65536)
    (room : base + i.toNat < p.pages * 16384) : Address p base i (base + i.toNat) :=
  address_of_index pagesOK (Memory.address_exact pagesOK room).word

theorem Address.physical (a : Address p base i j) : physicalIndex p base i = some j := by
  simp only [physicalIndex,a.exactByte,ite_eq_left a.capacity]

theorem Address.checked (a : Address p base i j) : index p base i = some j := by
  simp only [index,a.physical,bind,Option.bind_some,ite_eq_left a.logical]

def finish (p : Plan) (m : Memory.Machine) (host : List Word → Bool) : Outcome :=
  if m.env p.result = 0 then ⟨1,none⟩
  else if (m.env 4).toNat = 0 then ⟨2,none⟩
  else
    let offset := BitVec.ofNat 32 (Packing.bytes.offset p.scratch)
    let payload := Memory.slice m.mem offset.toNat (m.env p.slots).toNat
    ⟨if host payload then 4 else 3,some payload⟩

/-- The ABI's word pointer and byte pointer select the same payload.
Element counts stay in the caller's units in both layouts. -/
theorem finish_eq (p : Plan) (m : Memory.Machine) (host : List Word → Bool)
    (small : p.scratch < 2^30) :
    Memory.finish p m host = finish p m host := by
  simp only [Memory.finish,finish,Packing.offset,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 4 * p.scratch < 2^32),
    Nat.mod_eq_of_lt (by omega : p.scratch < 2^32),Nat.mul_div_cancel_left _ (by decide : 0 < 4)]

end Lorenz.Plugin.Packed
