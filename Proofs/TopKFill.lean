import Proofs.TopKSource

/-!
# Filling the selected prefix

The counted repeat reserves one pending copy of the cutoff for each
selected position. The scan replaces the first copies with readings
strictly above the cutoff, preserving input order and duplicates.
-/
namespace Lorenz.Library.TopK
open Lorenz.Stream Lorenz.Stream.Fold Scalar

private def copies : Expr := .bin .min (.var "k") (.lit 512)
private def reserve : Block :=
  .repeatWord "$repeat14" copies (.seq .skip (.step (.emit (.var "floor"))))

private def visit : Block :=
  let test := Expr.bin .gt (.var "x") (.var "floor")
  let put := Block.seq .skip (.step (.update (.var "i") "old" (.var "x") "hit"))
  let next := Block.step (.assign "i" (.bin .add (.var "i") (.lit 1)))
  .seq .skip (.branch (.cond test) (.seq put next) .skip)

/-- Attach the four statements to the parser's left-associated sequence. -/
def fillAfter (before : Block) : Block :=
  let start := Block.seq (.seq before reserve) (.step (.assign "i" (.lit 0)))
  let ready := Block.seq start (.step (.assign "hit" (.lit 0)))
  .seq ready (.scan (.each 0 "x") visit)

def fill : Block := fillAfter .skip

theorem fillAfter_exec (rs : Readers) (before : Block) (f : Frame)
    (closed : before.exits = false) :
    exec rs (fillAfter before) f = exec rs fill (exec rs before f) := by
  simp only [fill, fillAfter, exec_seq, exec_skip, Block.exits, closed,
    show reserve.exits = false from rfl, Bool.false_or, Bool.false_and, Bool.false_eq_true, ite_false]

/-- The private countdown appends without committing any positions. -/
private theorem reserve_mark (rs : Readers) (f : Frame) (live : f.stopped = false) :
    (exec rs reserve f).sink.mark = f.sink.mark := by
  let inv := fun (_ : Env) (s : Sink) (_ : Unit) => s.mark = f.sink.mark
  have push : Repeats rs (.seq .skip (.step (.emit (.var "floor")))) inv
      (fun _ => ((),false)) := fun _ _ active h => ⟨h,rfl,active⟩
  exact (repeated push copies "$repeat14" (fun _ _ _ h => h) (fun _ _ => rfl)
    f (a := ()) live rfl).1

private theorem replace (s : Sink) (n : Nat) (c x : Word) (seen : List Word)
    (mark : s.mark = 0) (room : seen.length < n)
    (words : s.data.reverse = seen ++ List.replicate (n - seen.length) c) :
    s.pending? seen.length = some c ∧
    (s.put seen.length x).data.reverse =
      seen ++ [x] ++ List.replicate (n - (seen.length + 1)) c := by
  rw [show n - seen.length = n - (seen.length + 1) + 1 by omega, List.replicate_succ] at words
  have lo : s.mark ≤ seen.length := by omega
  have hi : seen.length < s.size := by
    rw [← s.length_eq, ← List.length_reverse (as := s.data), words, List.length_append,
      List.length_cons]
    omega
  constructor
  · apply (s.pending?_eq_some_iff ..).mpr
    exact ⟨lo, hi, by simp [words]⟩
  · rw [s.put_data _ x lo hi, words, List.set_append_right _ _ (Nat.le_refl _)]
    simp

private def keep (c : Word) (seen : List Word) (x : Word) : List Word × Bool :=
  (if c < x then seen ++ [x] else seen, false)

private theorem kept (c : Word) (seen xs : List Word) :
    foldUntil (keep c) seen xs = seen ++ better xs c := by
  induction xs generalizing seen with
  | nil => simp [foldUntil, better]
  | cons x xs ih =>
    by_cases above : c < x <;> simp [foldUntil, keep, ih, better, above]

/-- Only prefixes that still fit can lead to the required result. This
allows the visit lemma to quantify over any next sample. -/
private def Holds (n : Nat) (c requested : Word) (e : Env) (s : Sink) (seen : List Word) :=
  e "floor" = c ∧ e "requested" = requested ∧
  (seen.length ≤ n ∧ seen.length < 2^32 →
    s.mark = 0 ∧ (e "i").toNat = seen.length ∧
    s.data.reverse = seen ++ List.replicate (n - seen.length) c)

open scoped Fold.Steps in
private theorem visit_step (rs : Readers) (n : Nat) (c requested : Word) :
    ImplementsUntil rs "x" visit (Holds n c requested) (keep c) := by
  rintro f seen x k live ⟨floor,req,old⟩
  by_cases take : c < x
  · by_cases fits : seen.length + 1 ≤ n ∧ seen.length + 1 < 2^32
    · obtain ⟨mark,i,words⟩ := old (by omega)
      obtain ⟨hit,data⟩ := replace f.sink n c x seen mark (by omega) words
      simp [visit,Holds,keep,flag,take,live,floor,req,i,hit,mark,data]
    · cases hit : f.sink.pending? (f.env "i").toNat <;>
        simp [visit,Holds,keep,flag,take,live,floor,req,hit] <;> omega
  · simpa [visit,Holds,keep,flag,take,live,floor,req] using old

/-- The strictly better samples occupy the front of the pending segment.
The unused slots retain their original copies of the cutoff. -/
theorem fill_exec (xs : List Word) (f : Frame) (live : f.stopped = false)
    (fresh : f.sink = .empty) (small : xs.length < 2^32) (limit : (f.env "k").toNat ≤ 512)
    (room : (better xs (f.env "floor")).length ≤ (f.env "k").toNat) :
    let t := exec [xs] fill f
    t.output.reverse = better xs (f.env "floor") ++
      List.replicate ((f.env "k").toNat - (better xs (f.env "floor")).length) (f.env "floor") ∧
    t.env "requested" = f.env "requested" ∧ t.stopped = false := by
  let n := (f.env "k").toNat
  let c := f.env "floor"
  let full := exec [xs] reserve f
  let start := (full.write "i" 0).write "hit" 0
  have clamp : copies.eval f.env = f.env "k" := by
    have le : f.env "k" ≤ 512#32 := BitVec.le_def.mpr limit
    simp [copies, Expr.eval, Expr.run, Bin.eval, le]
  obtain ⟨words,same,_,active⟩ := repeat_emit [xs] f copies "$repeat14" "floor" (by decide) live
  rw [clamp,fresh,Sink.empty_data,List.append_nil] at words
  have data : full.sink.data = List.replicate n c := words
  have mark : full.sink.mark = 0 := (reserve_mark [xs] f live).trans (by rw [fresh]; rfl)
  have init : Holds n c (f.env "requested") start.env start.sink [] := by
    have floor : full.env "floor" = c := same "floor" (by decide)
    have req : full.env "requested" = f.env "requested" := same "requested" (by decide)
    simp [Holds,start,Frame.env_write,sink_write,floor,req,mark,data]
  let result := exec [xs] (.scan (.each 0 "x") visit) start
  have done := scannedUntil (visit_step [xs] n c (f.env "requested")) 0 start 0 active init
  have state : Holds n c (f.env "requested") result.env result.sink (better xs c) := by
    have h := done.1
    change Holds _ _ _ result.env result.sink (foldUntil (keep c) [] xs) at h
    rwa [kept,List.nil_append] at h
  have short : (better xs c).length < 2^32 :=
    Nat.lt_of_le_of_lt (List.length_filter_le _ xs) small
  simp only [fill, fillAfter, exec_seq, exec_skip, exec_step, Act.apply, Expr.eval, Expr.run,
    Block.exits, show reserve.exits = false from rfl, Bool.false_or, Bool.false_and,
    Bool.false_eq_true, ite_false]
  exact ⟨(state.2.2 ⟨room,short⟩).2.2, state.2.1, done.2.2⟩

end Lorenz.Library.TopK
