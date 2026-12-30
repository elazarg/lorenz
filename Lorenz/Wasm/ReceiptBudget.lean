import Lorenz.Wasm.Receipt

/-!
# Bytes consumed when reading one pool result

The observer reads four fixed header bytes on a nonzero result. The receipt
parser then advances its cursor by one at every byte. The measured span
excludes any gap before the selected record and any trailing data. This
charge is independent of the instruction count and module size.
-/
namespace Lorenz.Wasm

variable {image : ByteArray} {ptr : Word} {count : Nat}

theorem lookupMeasured_denied (h : lookupMeasured image ptr = .ok (none,count)) :
    ptr = 0 ∧ count = 0 := by
  unfold lookupMeasured at h
  split at h
  · exact ⟨by assumption, (Prod.mk.inj (Except.ok.inj h)).2.symm⟩
  split at h
  · contradiction
  cases read : Read.receipt.run {bytes := image, pos := ptr.toNat} with
  | error => simp [read,bind,Except.bind] at h
  | ok v =>
    simp only [read,bind,Except.bind] at h
    split at h <;> first | contradiction | simp [pure,Except.pure] at h

/-- The charge comes from the cursor of the reader of these very bytes.
The bound includes everything from the first demand through the last event. -/
theorem lookupMeasured_span {r : Receipt}
    (h : lookupMeasured image ptr = .ok (some r,count)) :
    image.extract 0 4 = header ∧ 4 ≤ ptr.toNat ∧
    ∃ stop, Read.receipt.run {bytes := image, pos := ptr.toNat} = .ok (r,stop) ∧
      ptr.toNat ≤ stop.pos ∧ stop.pos ≤ image.size ∧ count = 4 + (stop.pos - ptr.toNat) := by
  unfold lookupMeasured at h
  split at h
  · simp [pure,Except.pure] at h
  split at h
  · contradiction
  rename_i good
  simp only [Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq,not_or,Nat.not_lt] at good
  refine ⟨Decidable.byContradiction good.1,good.2,?_⟩
  cases read : Read.receipt.run {bytes := image, pos := ptr.toNat} with
  | error => simp [read,bind,Except.bind] at h
  | ok v =>
    rcases v with ⟨packet,stop⟩
    simp only [read,bind,Except.bind] at h
    split at h
    · contradiction
    rename_i inside
    simp only [Bool.or_eq_true,decide_eq_true_eq,not_or,Nat.not_lt] at inside
    have eq := Prod.mk.inj (Except.ok.inj h)
    exact ⟨stop,by rw [Option.some.inj eq.1],inside.1,inside.2,eq.2.symm⟩

/-- A host bound covers every value returned by this particular function.
Memoryless word functions have no receipt to read. -/
structure ReceiptBound (m : Module) where
  bytes : Nat
  covers : ∀ env ptr, m.body.eval env m.arity = some ptr → m.image ≠ .empty →
    ∃ out count, lookupMeasured m.image ptr = .ok (out,count) ∧ count ≤ bytes

def ReceiptBound.empty {m : Module} (h : m.image = .empty) : ReceiptBound m :=
  ⟨0,by intro _ _ _ nonempty; contradiction⟩

end Lorenz.Wasm
