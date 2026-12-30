import Lorenz.Stream.Bindings
import Lorenz.Stream.Constants

/-!
# Simplify the setup of a measured pass

Constant propagation can turn an initial increment into an assignment.
Discard an earlier write only if the next write to that register occurs
before any read. This preserves the complete frame, including the order
of bindings, when execution reaches the first non-assignment.
-/
namespace Lorenz.Stream.Prefix
open Scalar

private def known : Expr → Option Word
  | .lit x => some x
  | _ => none

private def propagate (m : String → Option Word) : Bindings → Bindings
  | [] => []
  | (k,e)::bs =>
    let y := reduce m e
    (k,y) :: propagate (fun j => if j = k then known y else m j) bs

private theorem propagate_ok (bs : Bindings) (m : String → Option Word) (f : Frame)
    (ok : ∀ k x, m k = some x → f.env k = x) :
    run (propagate m bs) f = run bs f := by
  induction bs generalizing f m with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨k,e⟩ := b
    rw [propagate,run,run,reduce_eval _ _ ok,ih]
    intro j x val
    rw [Frame.env_write]
    by_cases h : j = k
    · rw [ite_eq_left h] at val ⊢
      rw [← reduce_eval m f.env ok]
      cases eq : reduce m e <;> simp [eq,known] at val
      exact val
    · rw [ite_eq_right h] at val ⊢
      exact ok j x val

private def clear (k : String) (f : Frame) :=
  { f with vars := f.vars.filter (·.1 != k) }

private theorem clear_write (k j : String) (x : Word) (f : Frame) :
    clear k (f.write j x) =
      if j = k then clear k f else (clear k f).write j x := by
  by_cases eq : j = k <;> simp [eq,clear,Frame.write,List.filter_filter,Bool.and_comm]

private theorem rewrite_same (k : String) (x : Word) (f : Frame) :
    (clear k f).write k x = f.write k x := by
  simp [clear,Frame.write,List.filter_filter]

private def overwrites (k : String) : Bindings → Bool
  | [] => false
  | (j,e)::bs => independent k e && (j == k || overwrites k bs)

private theorem overwrite_ok (k : String) (bs : Bindings) (kill : overwrites k bs)
    {f g : Frame} (h : clear k f = clear k g) : run bs f = run bs g := by
  induction bs generalizing f g with
  | nil => contradiction
  | cons b bs ih =>
    obtain ⟨j,e⟩ := b
    have agree (l) (ne : l ≠ k) : f.env l = g.env l := by
      have same := congrArg (fun a => (Frame.write a k 0).env l) h
      simpa only [rewrite_same,Frame.env_write,ite_eq_right ne] using same
    obtain ⟨free,next⟩ := Bool.and_eq_true_iff.mp kill
    rw [run,run,independent_eval free agree]
    by_cases eq : j = k
    · subst j
      rw [← rewrite_same k _ f,h,rewrite_same]
    · apply ih
      · simpa [eq] using next
      · rw [clear_write,clear_write,h]

private def discard : Bindings → Bindings
  | [] => []
  | (k,e)::bs =>
    let more := discard bs
    if overwrites k more then more else (k,e)::more

private theorem discard_ok (bs : Bindings) (f : Frame) : run (discard bs) f = run bs f := by
  induction bs generalizing f with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨k,e⟩ := b
    rw [run,← ih,discard]
    dsimp only
    split
    · rename_i kill
      apply overwrite_ok k _ kill
      rw [clear_write,ite_eq_left rfl]
    · rfl

/-- Limit repeated lookups on long prefixes. Larger blocks retain their
existing implementation. -/
def coalesce (bs : Bindings) :=
  if bs.length ≤ 256 then discard (propagate (fun _ => none) bs) else bs

theorem coalesce_ok (bs : Bindings) (f : Frame) : run (coalesce bs) f = run bs f := by
  unfold coalesce
  split
  · rw [discard_ok]
    exact propagate_ok _ _ _ (fun _ _ h => nomatch h)
  · rfl

end Lorenz.Stream.Prefix
