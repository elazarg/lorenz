import Lorenz.Stream.Rows
import Lorenz.Stream.Preserve

namespace Lorenz.Stream
open Scalar

/-- Every length variable denotes the actual number of reader elements. -/
def Frame.Sized (f : Frame) (names : List String) (rs : Readers) : Prop :=
  ∀ i, i < names.length → (f.env (Rows.lengthKey names i)).toNat = (readAt rs i).length

private def token (x : String) := "len(" ++ x ++ ")"

private theorem member (names : List String) (i : Nat) (valid : i < names.length) :
    Rows.lengthKey names i ∈ names.map token := by
  simp [Rows.lengthKey, List.getElem?_eq_getElem valid, token]

private theorem value (names : List String) (rs : Readers)
    (arity : rs.length = names.length) (unique : (names.map token).Nodup)
    (i : Nat) (valid : i < names.length) :
    ((names.zip rs).map fun (x,xs) => (token x, BitVec.ofNat 32 xs.length)).lookup
      (Rows.lengthKey names i) = some (BitVec.ofNat 32 (readAt rs i).length) := by
  induction names generalizing i rs with
  | nil => simp at valid
  | cons x names ih =>
    cases rs with
    | nil => simp at arity
    | cons xs rs =>
      simp only [List.length_cons, Nat.succ.injEq] at arity
      simp only [List.map_cons, List.nodup_cons] at unique
      cases i with
      | zero => simp [Rows.lengthKey, token, readAt]
      | succ i =>
        have bound := Nat.lt_of_succ_lt_succ valid
        have ne : Rows.lengthKey names i ≠ token x :=
          fun eq => unique.1 (eq ▸ member names i bound)
        change ((token x, BitVec.ofNat 32 xs.length) ::
          ((names.zip rs).map fun (y,ys) => (token y, BitVec.ofNat 32 ys.length))).lookup
            (Rows.lengthKey names i) = some (BitVec.ofNat 32 (readAt rs i).length)
        rw [List.lookup_cons, beq_eq_false_iff_ne.mpr ne]
        exact ih rs arity unique.2 i bound

/-- Reader lengths are exact at entry when the published names are distinct
and the supplied lengths fit the word ABI. Parameter values are irrelevant. -/
theorem Frame.Sized.start (names params : List String) (rs : Readers) (args : List Word)
    (distinct : ((names.map fun x => "len(" ++ x ++ ")") ++ params).Nodup)
    (arity : rs.length = names.length) (small : ∀ xs ∈ rs, xs.length < 2^32) :
    (Frame.start names params rs args).Sized names rs := by
  intro i hi
  obtain ⟨unique,_,disjoint⟩ := List.nodup_append.mp distinct
  have miss : (params.zip args).lookup (Rows.lengthKey names i) = none := by
    apply List.lookup_eq_none_iff.mpr
    intro p hp
    exact bne_iff_ne.mpr (disjoint _ (member names i hi) p.1 (List.of_mem_zip hp).1)
  have bound : i < rs.length := arity.symm ▸ hi
  have entry : readAt rs i ∈ rs := by
    simp [readAt, List.getElem?_eq_getElem bound]
  unfold Frame.env Frame.start
  rw [List.lookup_append, miss]
  simpa [token, Nat.mod_eq_of_lt (small _ entry)] using
    congrArg (fun v : Option Word => (v.getD 0).toNat) (value names rs arity unique i hi)

/-- A preceding block can write any names other than the length words. -/
theorem Frame.Sized.after {f : Frame} {names : List String} {rs : Readers}
    (h : f.Sized names rs) (b : Block)
    (kept : ∀ i, i < names.length → b.preserves (Rows.lengthKey names i) = true) :
    (Fold.exec rs b f).Sized names rs := by
  intro i hi
  rw [b.env_eq _ rs f (kept i hi)]
  exact h i hi

/-- The same entry evidence supplies the length assumption for record scans. -/
theorem Frame.Sized.rows {f : Frame} {names : List String} {rs : Readers}
    (h : f.Sized names rs) {inputs : Rows.Views}
    (valid : ∀ p ∈ inputs, p.1 < names.length ∧ p.2.length < 2^32) :
    Rows.Sized names inputs rs f :=
  fun p hp => ⟨h _ (valid p hp).1, (valid p hp).2⟩

end Lorenz.Stream
