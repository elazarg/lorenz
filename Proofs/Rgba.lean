import Lorenz.Stream.RowMap

/-!
# RGB24 to opaque RGBA8

The shape check rejects a partial triple before the scan starts.
A wide channel stops the scan, leaving only the already converted
pixels in scratch. The return flag distinguishes this prefix from a
complete image, including the empty image.
-/
namespace Lorenz.Library.Rgba
open Lorenz.Stream Lorenz.Stream.Fold Scalar

/-- The red byte occupies the low end of a little-endian word. -/
def pack (p : Rows.Triple) : Word := BitVec.ofNat 32
  (p.1.toNat + 256 * p.2.1.toNat + 65536 * p.2.2.toNat + 16777216 * 255)

def payload (xs : List Word) := (Rows.triples xs).map pack

def Octets (xs : List Word) := xs.all fun x => x.toNat < 256

abbrev Valid (xs : List Word) := xs.length % 3 = 0 ∧ Octets xs

private theorem small_or {a b : Nat} :
    a ||| b < 256 ↔ a < 256 ∧ b < 256 :=
  ⟨fun h => ⟨Nat.lt_of_le_of_lt Nat.left_le_or h, Nat.lt_of_le_of_lt Nat.right_le_or h⟩,
   fun h => Nat.or_lt_two_pow (n := 8) h.1 h.2⟩

private theorem in_range (r g b : Word) :
    ¬ (255#32 < r ||| g ||| b) ↔ Octets [r,g,b] := by
  rw [BitVec.lt_def, BitVec.toNat_or, BitVec.toNat_or]
  change ¬ (255 < r.toNat ||| g.toNat ||| b.toNat) ↔ _
  rw [show ∀ n : Nat, (¬255 < n) ↔ n < 256 from fun n => by omega,
    small_or, small_or]
  simp [Octets, and_assoc]

private theorem join (i a b : Nat) (h : a < 2^i) : a ||| (2^i * b) = a + 2^i * b := by
  rw [Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt h, Nat.add_comm]

private theorem pack_eq (r g b : Word) (h : Octets [r,g,b]) :
    (r ||| (g <<< 8) ||| (b <<< 16) ||| 4278190080#32) = pack (r,g,b) := by
  simp [Octets] at h
  have green : (g <<< 8).toNat = 2^8 * g.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  have blue : (b <<< 16).toNat = 2^16 * b.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_or, green, blue, pack, BitVec.toNat_ofNat]
  change (r.toNat ||| 2^8*g.toNat ||| 2^16*b.toNat ||| 2^24*255) = _
  rw [join 8 _ _ h.1, join 16 _ _ (by omega), join 24 _ _ (by omega)]
  exact (Nat.mod_eq_of_lt (by omega)).symm

private def convert (p : Rows.Triple) : Option (List Word) :=
  if Octets (Rows.words p) then some [pack p] else none

def decode (xs : List Word) : List Word × Word :=
  if xs.length % 3 = 0 then RowMap.result convert (Rows.triples xs) else ([],0)

private theorem converted (ps : List Rows.Triple) :
    ((RowMap.result convert ps).2 ≠ 0 ↔ Octets (ps.flatMap Rows.words)) ∧
    (Octets (ps.flatMap Rows.words) → RowMap.result convert ps = (ps.map pack,1)) := by
  induction ps with
  | nil => simp [RowMap.result, Octets]
  | cons p ps ih =>
    have split : Octets ((p::ps).flatMap Rows.words) ↔ Octets (Rows.words p) ∧
        Octets (ps.flatMap Rows.words) := by
      simp only [Octets, List.flatMap_cons, List.all_append, Bool.and_eq_true_iff]
    rw [split, RowMap.result, convert, List.map_cons]
    by_cases ok : Octets (Rows.words p)
    · rw [ite_eq_left ok, and_iff_right ok]
      exact ⟨ih.1, fun h => by rw [ih.2 h]; rfl⟩
    · rw [ite_eq_right ok]
      simp [ok]

theorem accepted (xs : List Word) : (decode xs).2 ≠ 0 ↔ Valid xs := by
  by_cases h : xs.length % 3 = 0
  · rw [decode, ite_eq_left h, (converted _).1, Rows.triples_pack xs h, Valid, and_iff_right h]
  · simp [decode, Valid, h]

theorem complete {xs : List Word} (h : Valid xs) : decode xs = (payload xs,1) := by
  rw [decode, ite_eq_left h.1]
  exact (converted _).2 (by rw [Rows.triples_pack _ h.1]; exact h.2)

private def test : Expr := .bin .gt
  (.bin .bor (.bin .bor (.var "p.r") (.var "p.g")) (.var "p.b")) (.lit 255)

private def pixel : Expr := .bin .bor
  (.bin .bor (.bin .bor (.var "p.r") (.bin .shl (.var "p.g") (.lit 8)))
    (.bin .shl (.var "p.b") (.lit 16))) (.lit 4278190080)

private def visit : Block := .seq .skip (.branch (.cond test)
  (.seq (.seq .skip (.step (.assign "ok" (.lit 0)))) (.step .stop))
  (.seq .skip (.step (.emit pixel))))

private def keys := ["p.r","p.g","p.b"]
def body := RowMap.body "pixels" "ok" 15 keys visit

open scoped Fold.Steps in
private theorem one (rs : Readers) : ImplementsRows rs keys none visit Rows.words
    (RowMap.Holds "ok") (RowMap.step convert) := by
  rintro f v j ⟨r,g,b⟩ _ live ⟨ok,data⟩
  by_cases valid : Octets [r,g,b]
  · have test_ok := (in_range r g b).mpr valid
    simp [RowMap.Holds, RowMap.step, visit, bindRow, keys, Rows.words, test, pixel, convert,
      flag, live, ok, data, valid, test_ok, pack_eq r g b valid]
  · have test_bad := Decidable.not_not.mp (mt (in_range r g b).mp valid)
    simp [RowMap.Holds, RowMap.step, visit, bindRow, keys, Rows.words, test, convert,
      flag, data, valid, test_bad]

/-- This also specifies the scratch prefix after a wide channel. -/
theorem run (f : Func) (checked : f.body = body) (readers : f.readers = ["pixels"])
    (params : f.params = []) (xs : List Word) (small : xs.length < 2^32) :
    f.run [xs] [] = decode xs :=
  RowMap.run f checked readers params xs small (Rows.triples xs) (Rows.triples_pack xs)
    (by decide) (by decide) (fun _ => rfl) (by decide) (by decide) (one [xs])

end Lorenz.Library.Rgba
