import Lorenz.Gpu.Elf

/-!
# Where the checked kernel and its requirements come from

Successful decoding gives disjoint, in-bounds slices of the submitted
file. The descriptor at the first slice explicitly identifies the second
and agrees with the reported register blocks and memory requirements.
This is a fact about the decoded layout. Device execution and resource
enforcement are separate obligations.
-/
namespace Lorenz.Gpu.Elf

/-- File offsets of the descriptor and the kernel. -/
def Image.Linked (image : Image) (b : ByteArray) : Prop :=
  ∃ kd text, kd + 64 ≤ text ∧
    text + image.code.size ≤ b.size ∧
    0 < image.code.size ∧ image.code.size ≤ maxCodeBytes ∧
    image.descriptor.size = 64 ∧
    image.descriptor = b.extract kd (kd+64) ∧
    image.code = b.extract text (text+image.code.size) ∧
    image.Matches image.descriptor (text+4096-kd)

theorem imageAt_linked {b : ByteArray} {kd text size : Nat} {m : Metadata} {image : Image}
    {usesVcc : Bool} (h : imageAt b kd text size m usesVcc = .ok image) :
    image.Linked b ∧ image.toMetadata = m := by
  unfold imageAt at h
  split at h
  · rename_i ranges
    obtain ⟨disjoint,inside,pos,cap⟩ := ranges
    dsimp only at h
    split at h
    · rename_i matched
      cases h
      have d : kd+64 ≤ b.size := by omega
      refine ⟨⟨kd,text,disjoint,?_⟩,rfl⟩
      simp only [ByteArray.size_extract,Nat.min_eq_left inside,Nat.min_eq_left d,
        Nat.add_sub_cancel_left,true_and]
      exact ⟨inside,pos,cap,matched⟩
    · contradiction
  · contradiction

private theorem step {α β : Type} {r : Except String α} {f : α → Except String β} {v : β}
    (ok : (r >>= f) = .ok v) : ∃ x, r = .ok x ∧ f x = .ok v := by
  cases r with
  | ok x => exact ⟨x,rfl,ok⟩
  | error => contradiction

/-- The ABI, counts and required workgroup size all come from the same
bounded note payload identified by the file's length field. -/
def Metadata.Reported (m : Metadata) (b : ByteArray) : Prop :=
  ∃ n, little b 516 4 = some n ∧ n ≤ MsgPack.maxBytes ∧ 532+n ≤ b.size ∧
    Metadata.decode (b.extract 532 (532+n)) = .ok m

theorem readNote_reported {b : ByteArray} {m : Metadata}
    (h : readNote b = .ok m) : m.Reported b := by
  unfold readNote at h
  split at h
  · contradiction
  · rename_i n eq
    split at h
    · rename_i inside
      exact ⟨n,eq,inside.1,inside.2,h⟩
    · contradiction

theorem decode_linked {bytes : ByteArray} {image : Image}
    (decoded : decode bytes = .ok image) : image.Linked bytes ∧ image.Reported bytes := by
  unfold decode at decoded
  obtain ⟨_,_,ok⟩ := step decoded
  obtain ⟨_,note,ok⟩ := step ok
  obtain ⟨_,_,ok⟩ := step ok
  obtain ⟨_,stored,ok⟩ := step ok
  obtain ⟨_,_,ok⟩ := step ok
  cases ok
  obtain ⟨linked,reported⟩ := imageAt_linked stored
  exact ⟨linked,reported.symm ▸ readNote_reported note⟩

end Lorenz.Gpu.Elf
