import Lorenz.Stream.Until

/-!
# Counting and recording alarms

Both scans use the same unsigned threshold, including equality. The
second scan replaces one reserved word per hit in increasing input
order. The leading tag is already present in the recorded prefix.
-/
namespace Lorenz.Library.Alarms
open Lorenz.Stream Lorenz.Stream.Fold Scalar

def hits (xs : List Word) (floor : Word) := xs.countP (fun x => decide (floor ≤ x))

/-- Zero-based input positions, starting at `base` for a suffix. -/
def positions (xs : List Word) (floor : Word) (base : Nat := 0) :=
  (xs.zipIdx base).filterMap fun (x,i) => if floor ≤ x then some (BitVec.ofNat 32 i) else none

theorem positions_length (xs : List Word) (floor : Word) (base : Nat := 0) :
    (positions xs floor base).length = hits xs floor := by
  induction xs generalizing base with
  | nil => rfl
  | cons x xs ih =>
    have rest := ih (base+1)
    by_cases high : floor ≤ x <;>
      simp [positions,hits,high] at rest ⊢ <;> omega

theorem hits_le (xs : List Word) (floor : Word) : hits xs floor ≤ xs.length :=
  List.countP_le_length

def high : Expr := .bin .ge (.var "x") (.var "floor")

def inc (key : String) : Block := .step (.assign key (.bin .add (.var key) (.lit 1)))

private def tally : Block := .seq .skip (.branch (.cond high) (.seq .skip (inc "count")) .skip)

def countScan : Block := .scan (.each 0 "x") tally

private def Counting (start : Frame) (e : Env) (s : Sink) (n : Word) :=
  e "floor" = start.env "floor" ∧ e "slots" = start.env "slots" ∧
    e "limit" = start.env "limit" ∧ s = start.sink ∧ e "count" = n

private def counted (floor n x : Word) : Word × Bool :=
  (if floor ≤ x then n+1 else n, false)

open scoped Fold.Steps in
private theorem count_visit (rs : Readers) (start : Frame) :
    ImplementsUntil rs "x" tally (Counting start) (counted (start.env "floor")) := by
  rintro f n x k live ⟨floor,slots,limit,sink,count⟩
  by_cases take : start.env "floor" ≤ x <;>
    simp [tally,high,inc,Counting,counted,flag,ge_iff_le,live,floor,slots,limit,sink,count,take]

private theorem counted_eq (xs : List Word) (floor n : Word) :
    foldUntil (counted floor) n xs = n + BitVec.ofNat 32 (hits xs floor) := by
  induction xs generalizing n with
  | nil => simp [hits,foldUntil]
  | cons x xs ih =>
    by_cases take : floor ≤ x <;>
      simp [foldUntil,counted,ih,hits,take,BitVec.ofNat_add,
        BitVec.add_assoc,BitVec.add_comm]

theorem count_exec (xs : List Word) (f : Frame) (live : f.stopped = false)
    (zero : f.env "count" = 0) :
    let t := exec [xs] countScan f
    t.env "floor" = f.env "floor" ∧ t.env "slots" = f.env "slots" ∧
      t.env "limit" = f.env "limit" ∧ t.sink = f.sink ∧
      t.env "count" = BitVec.ofNat 32 (hits xs (f.env "floor")) ∧ t.stopped = false := by
  obtain ⟨⟨a,b,c,d,h⟩,_,stop⟩ :=
    scannedUntil (count_visit [xs] f) 0 f 0 (a := 0) live ⟨rfl,rfl,rfl,rfl,zero⟩
  simp [counted_eq] at h
  exact ⟨a,b,c,d,h,stop⟩

private def visit : Block :=
  let put := Block.step (.update (.var "pos") "old" (.var "i") "hit")
  let save := Block.seq (.seq .skip put) (inc "pos")
  .seq (.seq .skip (.branch (.cond high) save .skip)) (inc "i")

def fill : Block :=
  let reset := Block.seq .skip (.step (.assign "i" (.lit 0)))
  let position := Block.seq reset (.step (.assign "pos" (.lit 1)))
  let start := Block.seq position (.step (.assign "hit" (.lit 0)))
  .seq start (.scan (.each 0 "x") visit)

private def recordHit (floor : Word) (p : Nat × List Word) (x : Word) :
    (Nat × List Word) × Bool :=
  ((p.1+1, if floor ≤ x then p.2 ++ [BitVec.ofNat 32 p.1] else p.2),false)

private theorem recorded (xs : List Word) (floor : Word) (i : Nat) (seen : List Word) :
    (foldUntil (recordHit floor) (i,seen) xs).2 = seen ++ positions xs floor i := by
  induction xs generalizing i seen with
  | nil => simp [foldUntil,positions]
  | cons x xs ih =>
    by_cases take : floor ≤ x <;> simp [foldUntil,recordHit,ih,positions,take]

/-- A nonempty suffix of reserved zeros ensures both the pending read
and the in-place replacement succeed at exactly the next position. -/
private theorem replace (s : Sink) (seen : List Word) (n : Nat) (x : Word)
    (mark : s.mark = 0) (room : seen.length < n)
    (data : s.data.reverse = seen ++ List.replicate (n - seen.length) 0) :
    s.pending? seen.length = some 0 ∧
    (s.put seen.length x).data.reverse =
      seen ++ [x] ++ List.replicate (n - (seen.length + 1)) 0 := by
  rw [show n - seen.length = n - (seen.length+1) + 1 by omega, List.replicate_succ] at data
  have lo : s.mark ≤ seen.length := by omega
  have hi : seen.length < s.size := by
    rw [← s.length_eq, ← List.length_reverse (as := s.data), data, List.length_append,
      List.length_cons]
    omega
  refine ⟨(s.pending?_eq_some_iff ..).mpr ⟨lo,hi,by simp [data]⟩,?_⟩
  rw [s.put_data _ x lo hi,data,List.set_append_right _ _ (Nat.le_refl _)]
  simp

private def Filling (f : Frame) (n : Nat) (e : Env) (s : Sink) (p : Nat × List Word) :=
  e "floor" = f.env "floor" ∧ e "limit" = f.env "limit" ∧
    e "i" = BitVec.ofNat 32 p.1 ∧
    (p.2.length ≤ n → s.mark = 0 ∧ (e "pos").toNat = p.2.length ∧
      s.data.reverse = p.2 ++ List.replicate (n - p.2.length) 0)

open scoped Fold.Steps in
private theorem record_visit (rs : Readers) (f : Frame) (n : Nat) (small : n < 2^32) :
    ImplementsUntil rs "x" visit (Filling f n) (recordHit (f.env "floor")) := by
  rintro s ⟨i,seen⟩ x k live ⟨floor,limit,index,old⟩
  dsimp only at index old
  by_cases take : f.env "floor" ≤ x
  · by_cases room : seen.length < n
    · obtain ⟨mark,pos,data⟩ := old (Nat.le_of_lt room)
      obtain ⟨hit,out⟩ := replace s.sink seen n (BitVec.ofNat 32 i) mark room data
      simp [visit,inc,high,Filling,recordHit,flag,ge_iff_le,take,live,floor,limit,index,
        mark,pos,hit,out,BitVec.ofNat_add,Nat.mod_eq_of_lt (show seen.length+1 < 2^32 by omega)]
    · cases hit : s.sink.pending? (s.env "pos").toNat <;>
        simp [visit,inc,high,Filling,recordHit,flag,ge_iff_le,take,live,floor,limit,index,hit,
          BitVec.ofNat_add] <;> omega
  · simpa [visit,inc,high,Filling,recordHit,flag,ge_iff_le,take,live,floor,limit,index,
      BitVec.ofNat_add] using old

theorem fill_exec (xs : List Word) (f : Frame) (live : f.stopped = false)
    (mark : f.sink.mark = 0) (n : Nat) (small : n < 2^32)
    (count : n = hits xs (f.env "floor") + 1)
    (data : f.sink.data.reverse = List.replicate n 0) :
    let t := exec [xs] fill f
    t.output.reverse = 0 :: positions xs (f.env "floor") ∧ t.env "limit" = f.env "limit" := by
  let start := ((f.write "i" 0).write "pos" 1).write "hit" 0
  have init : Filling f n start.env start.sink (0,[0]) := by
    simp [Filling,start,Frame.env_write,sink_write,mark,data,count,List.replicate_succ]
  let t := exec [xs] (.scan (.each 0 "x") visit) start
  have result := (scannedUntil (record_visit [xs] f n small) 0 start 0 live init).1
  change Filling f n t.env t.sink (foldUntil _ _ xs) at result
  obtain ⟨_,limit,_,ok⟩ := result
  rw [recorded] at ok
  have size : ([0] ++ positions xs (f.env "floor")).length = n := by
    simp [positions_length,count]
  obtain ⟨_,_,out⟩ := ok (Nat.le_of_eq size)
  rw [size,Nat.sub_self,List.replicate_zero,List.append_nil] at out
  simp only [fill,exec_seq,exec_step,exec_skip,Act.apply,Block.exits,Bool.false_or,
    Bool.false_and,Bool.false_eq_true,ite_false]
  exact ⟨out,limit⟩

end Lorenz.Library.Alarms
