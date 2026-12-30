import Lorenz.Proof
import Lorenz.Stream.Fold

/-! Exact output of the checked two-owner append, including both refusal paths. -/
namespace Lorenz.Library.Append
open Named Store

def source := include_str "../lib/append.lorlib"
def appendAll := vproc "appendAll" from source
abbrev api := appendAll.api
abbrev provider := appendAll.provider

/-- The old allocation is kept if the suffix fits. A resize has to buy
the whole new block before it can release the old one. -/
def joined (dst src : Buffer) : Buffer :=
  ⟨dst.data ++ src.data,
    if dst.data.length + src.data.length ≤ dst.cap then dst.cap
    else dst.required src.data.length, by
      rw [List.length_append]
      unfold Buffer.required
      split <;> omega⟩

theorem joined_data (dst src : Buffer) :
    (joined dst src).data = dst.data ++ src.data := rfl

theorem joined_spare (dst src : Buffer) :
    (joined dst src).spare =
      if src.data.length ≤ dst.spare then dst.spare - src.data.length
      else 2 * dst.cap - (dst.data.length + src.data.length) := by
  have := dst.fits
  split <;> unfold Buffer.spare at * <;>
    simp only [joined, Buffer.required, List.length_append] <;> split <;> omega

/-- Only the number of words appended must fit the stream's width word.
The size of the destination and the free space are natural numbers. -/
def result (dst src : Buffer) (free : Nat) : Sum Buffer Buffer × Buffer × Unit :=
  if src.data.length < 2^32 ∧ dst.required src.data.length ≤ free then
    (.inl (joined dst src), src, ())
  else (.inr dst, src, ())

def law : api.Law := fun (dst,src,_) free out => out = result dst src free

namespace CodeProof
open Lorenz.Stream

private def body : Block := .seq .skip (.step (.emit (.var "x")))

private def copy (xs : List Word) : List Word :=
  ((((Block.scan (.each 0 "x") body).code [xs]).run Stream.sem
    (Frame.start ["src"] [] [xs] []) 0).1).output.reverse

private abbrev Rest := Word × Buffer × Unit

private def check (d r : Buffer) : Sum ((Buffer × Word) × Rest) (Buffer × Rest) :=
  let w := (copy r.data).length
  let rest := (BitVec.ofNat 32 d.spare,r,())
  if w ≤ StreamPrice.wordLimit ∧ w < 2^32 then .inl ((d,BitVec.ofNat 32 w),rest) else .inr (d,rest)

private def writeCopy (p : Pending) (xs : List Word) : Buffer :=
  write p (fun i => (copy xs).toArray[i]?.getD 0)

/-- Expose the plan, reservation and write selected by the checked source.
The hidden word in `Rest` carries the destination's original spare snapshot. -/
private theorem checked : ∀ (d r : Buffer) (s : Nat) (Q : api.Output → Prop),
    appendAll.casesOf (d,r,()) s Q =
    (check d r).elim (fun x =>
      (x.1.1.reserve (min x.1.2.toNat StreamPrice.wordLimit) s).elim
        (fun p => Q (.inl (writeCopy p x.2.2.1.data),x.2.2))
        (fun old => Q (.inr old,x.2.2)))
      (fun x => Q (.inr x.1,x.2.2)) := by
  kernel_rfl

open Stream.Fold

private theorem visit (xs : List Word) :
    Stream.Fold.Implements [xs] "x" body (fun _ out => out) (fun out x => x :: out) := by
  intro f x k
  exact ⟨f.sink.push_data x, rfl⟩

private theorem copy_eq (xs : List Word) : copy xs = xs := by
  have h := scanned (visit xs) rfl 0 (Frame.start ["src"] [] [xs] []) 0
  change _ = List.foldl (fun out x => x :: out) ([] : List Word) xs at h
  rw [← List.foldr_reverse (f := List.cons), List.foldr_cons_nil] at h
  exact (congrArg List.reverse h).trans (List.reverse_reverse _)

private theorem written {dst src : Buffer} {free : Nat} {p : Pending}
    (h : dst.reserve src.data.length free = .inl p) :
    writeCopy p src.data = joined dst src := by
  obtain ⟨same,width,cap⟩ := Buffer.ready_spec h
  simp only [writeCopy, copy_eq, write, joined]
  congr 1
  · rw [same, width]
    congr 1
    apply List.ext_getElem (by simp)
    intro i _ hi
    simp [List.getElem?_eq_getElem hi]

end CodeProof

open CodeProof in
theorem certified : api.certifies law provider := by
  apply appendAll.certify
  rintro ⟨(dst : Buffer), (src : Buffer), _⟩ free
  erw [checked dst src free]
  by_cases small : src.data.length < 2^32
  · have le : src.data.length ≤ StreamPrice.wordLimit := by unfold StreamPrice.wordLimit; omega
    simp only [check, copy_eq, le, small, and_self, ite_true, Sum.elim_inl,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.min_eq_left le]
    apply dst.reserve_cases src.data.length free
    · intro p enough ok
      simp [law, result, small, enough, written (src := src) ok]
      rfl
    · intro short
      simp [law, result, Nat.not_le.mpr short]
      rfl
  · simp [check, copy_eq, small, law, result]
    rfl

theorem output (dst src : Buffer) (free : Nat) :
    appendAll.output (dst,src,()) free = result dst src free :=
  appendAll.satisfies certified (dst,src,()) free

theorem source_unchanged (dst src : Buffer) (free : Nat) :
    (appendAll.output (dst,src,()) free).2.1 = src := by
  rw [output]
  unfold result
  split <;> rfl

theorem success_iff (dst src : Buffer) (free : Nat) :
    appendAll.output (dst,src,()) free = (.inl (joined dst src),src,()) ↔
      src.data.length < 2^32 ∧ dst.required src.data.length ≤ free := by
  rw [output]
  change result dst src free = (.inl (joined dst src),src,()) ↔ _
  unfold result
  split <;> simp <;> omega

theorem refusal_iff (dst src : Buffer) (free : Nat) :
    appendAll.output (dst,src,()) free = (.inr dst,src,()) ↔
      2^32 ≤ src.data.length ∨ free < dst.required src.data.length := by
  rw [output]
  change result dst src free = (.inr dst,src,()) ↔ _
  unfold result
  split <;> simp <;> omega

/-- Substitution preserves both owners and the exact cutoff when the selected
provider has been proved to satisfy the same functional law. -/
theorem replacement (impl : api.Implementation) (ok : impl.realizes law)
    (dst src : Buffer) (free : Nat) :
    (impl.code.run Store.sem (dst,src,()) free).1 = appendAll.output (dst,src,()) free := by
  rw [output]
  exact ok (dst,src,()) free

theorem certified_replacement {p : Procedure} (ok : api.accepts p = true)
    (cert : api.certifies law p) (dst src : Buffer) (free : Nat) :
    ((api.bind p ok).code.run Store.sem (dst,src,()) free).1 =
      appendAll.output (dst,src,()) free :=
  replacement (api.bind p ok) ((Signature.certifies_iff ok law).mp cert) dst src free

end Lorenz.Library.Append
