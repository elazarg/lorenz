import Proofs.PayoutPolicy

/-! The original scans every pair. The optimized scan can stop after
discovering a previous occurrence, so it promises a complete sum only
for a first occurrence. -/
namespace Lorenz.Library.Payout.Batch
open Lorenz.Stream Lorenz.Stream.Fold Scalar

private structure Acc where
  cursor : Word
  same : Bool
  first : Bool
  sum : Word

private def advance (fast : Bool) (target pos : Word) (a : Acc) (y : Word) : Acc × Bool :=
  let c := a.cursor + 1
  if a.cursor &&& 1 = 0 then
    if target = y then
      if a.cursor < pos then (⟨if fast then a.cursor else c,true,false,a.sum⟩,fast)
      else (⟨c,true,fast || a.first,a.sum⟩,false)
    else (⟨c,false,a.first,a.sum⟩,false)
  else (⟨c,a.same,a.first,if a.same then a.sum + y else a.sum⟩,false)

def locals := ["cursor","first","same","sum","y"]

private def Represents (start : Frame) (e : Env) (s : Sink) (a : Acc) : Prop :=
  e "cursor" = a.cursor ∧ e "same" = flag a.same ∧ e "first" = flag a.first ∧
  e "sum" = a.sum ∧ s = start.sink ∧ ∀ key, key ∉ locals → e key = start.env key

open scoped Fold.Steps in
private theorem visit_step (rs : Readers) (fast : Bool) (start : Frame) :
    ImplementsUntil rs "y" (batchVisit fast) (Represents start)
      (advance fast (start.env "x") (start.env "position")) := by
  rintro f ⟨c,same,first,total⟩ y k active ⟨cursor,eq,flagFirst,sum,sink,keep⟩
  have target := keep "x" (by decide)
  have pos := keep "position" (by decide)
  dsimp only at cursor eq flagFirst sum
  cases fast <;> by_cases even : c &&& 1#32 = 0#32
  all_goals
    first
    | have _ : c &&& 1#32 = 0#32 := even
      by_cases matchKey : start.env "x" = y <;> by_cases earlier : c < start.env "position"
    | cases same
  all_goals
    first
    | have le := BitVec.not_le.mpr earlier
    | have le := BitVec.not_lt.mp earlier
    | skip
    simp [batchVisit,Represents,advance,flag, *]
    intro key outside
    have orig := keep key outside
    simp [locals] at outside
    simp [outside, orig]

/-- A previous key at a smaller word offset disqualifies this occurrence.
The position counter is an unsigned word, just as in the two providers. -/
def firstAt (target pos : Word) : Word → List Word → Bool
  | _, [] => true
  | i, [key] => !(target == key && decide (i < pos))
  | i, key :: _ :: rest =>
    !(target == key && decide (i < pos)) && firstAt target pos (i + 1 + 1) rest

/-- Sum the amounts in complete matching pairs with i32 arithmetic. -/
def amount (target : Word) : List Word → Word
  | key :: x :: rest => (if target = key then x else 0) + amount target rest
  | _ => 0

theorem even_iff (c : Word) : c &&& 1#32 = 0#32 ↔ c.toNat % 2 = 0 := by
  rw [← BitVec.toNat_inj]
  simp [BitVec.toNat_and,Nat.and_one_is_mod]

theorem odd {c : Word} (h : c &&& 1#32 = 0#32) : (c+1#32) &&& 1#32 ≠ 0#32 := by
  simp [even_iff,BitVec.toNat_add] at *
  omega

theorem even_next {c : Word} (h : c &&& 1#32 = 0#32) :
    (c+1#32+1#32) &&& 1#32 = 0#32 := by
  simp [even_iff,BitVec.toNat_add] at *
  omega

private theorem pairs (fast : Bool) (target pos : Word) (xs : List Word)
    (c : Word) (even : c &&& 1#32 = 0#32) (same first : Bool) (sum : Word)
    (active : fast = true → first = true) :
    let result := foldUntil (advance fast target pos) ⟨c,same,first,sum⟩ xs
    result.first = (first && firstAt target pos c xs) ∧
      (fast = false ∨ result.first = true → result.sum = sum + amount target xs) := by
  have hold : (fast || first) = first := by cases fast <;> simp_all
  match xs with
  | [] => simp [foldUntil, firstAt, amount]
  | [key] =>
    by_cases sameKey : target = key <;> by_cases earlier : c < pos <;>
      simp [foldUntil, advance, firstAt, amount, even, sameKey, earlier, hold]
  | key :: x :: rest =>
    have ih := pairs fast target pos rest (c+1+1) (even_next even)
    by_cases sameKey : target = key
    · by_cases earlier : c < pos
      · cases fast with
        | true => simp [foldUntil,advance,firstAt,even,sameKey,earlier]
        | false =>
          simpa [foldUntil,advance,firstAt,amount,even,odd even,sameKey,earlier,
            BitVec.add_assoc] using
            ih true false (sum + x) (by decide)
      · simpa [foldUntil,advance,firstAt,amount,even,odd even,sameKey,earlier,hold,
          BitVec.add_assoc] using ih true first (sum+x) active
    · have miss : (target == key) = false := by simp [sameKey]
      simpa [foldUntil,advance,firstAt,amount,even,odd even,sameKey,miss] using
        ih false first sum active

/-- The two implementations agree on eligibility. A duplicate's partial
sum can differ after the optimized scan breaks. The original scan always
finishes the sum, and the optimized one does so for first occurrences. -/
def BatchScan (fast : Bool) (body : Block) : Prop :=
  ∀ (batch policy : List Word) (f : Frame) (k : Nat),
    f.stopped = false → f.env "cursor" = 0 → f.env "same" = 0 →
    f.env "first" = 1 → f.env "sum" = 0 →
    let t := (((Block.scan (.each 0 "y") body).code [batch,policy]).run sem f k).1
    t.env "first" = flag (firstAt (f.env "x") (f.env "position") 0 batch) ∧
    (fast = false ∨ t.env "first" = 1 → t.env "sum" = amount (f.env "x") batch) ∧
    t.sink = f.sink ∧ t.cursors = f.cursors ∧ t.stopped = false ∧
    ∀ key, key ∉ locals → t.env key = f.env key

theorem batch_visit (fast : Bool) : BatchScan fast (batchVisit fast) := by
  intro batch policy f k live current same first sum
  have init : Represents f f.env f.sink ⟨0,false,true,0⟩ :=
    ⟨current,same,first,sum,rfl,fun _ _ => rfl⟩
  obtain ⟨⟨_,_,flagged,total,sink,others⟩,cursor,active⟩ :=
    scannedUntil (visit_step [batch,policy] fast f) 0 f k live init
  obtain ⟨eligible,amount_eq⟩ := pairs fast (f.env "x") (f.env "position") batch
    0 (by decide) false true 0 (by simp)
  refine ⟨flagged.trans (congrArg flag (by simpa [readAt] using eligible)),?_,sink,cursor,active,others⟩
  intro own
  refine total.trans ?_
  apply Eq.trans (amount_eq (by
    rcases own with plain | first
    · exact .inl plain
    · have present := flagged.symm.trans first
      simp [flag] at present
      exact .inr present))
  simp

theorem batch (fast : Bool) :
    ∃ b, visits 0 (if fast then onceSource else source) = some [b] ∧ BatchScan fast b :=
  ⟨_, batches fast, batch_visit fast⟩

end Lorenz.Library.Payout.Batch
