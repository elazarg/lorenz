import Lorenz.Stream.RowFold
import Proofs.PayoutBatch

/-!
# First occurrences and totals in a record scan

The inner loop stops as soon as it sees an earlier payment to this payee.
Only a first occurrence needs a complete total. Relate the record ordinal
used by the source to the word offset used by the payout model.
-/
namespace Lorenz.Library.Allowance.Records
open Lorenz.Stream Lorenz.Stream.Fold Scalar Payout.Batch

def fields (p : Word × Word) : List Word := [p.1,p.2]

/-- An ordinal beyond the last representable pair compares after every
complete pair, even in a visit considered in isolation. -/
def pos (j : Nat) := BitVec.ofNat 32 (min (j*2) (2^32-1))

def innerVisit : Block :=
  let stop := Block.seq (.seq .skip (.step (.assign "first" (.lit 0)))) (.step .stop)
  let earlier := Block.branch (.cond (.bin .lt (.var "j") (.var "i"))) stop .skip
  let add := Block.step (.assign "total" (.bin .add (.var "total") (.var "q.amount")))
  .seq .skip (.branch (.cond (.bin .eq (.var "q.payee") (.var "p.payee")))
    (.seq (.seq .skip earlier) add) .skip)

def innerAt (d : Nat) := Rows.scan d 0 ["q.payee","q.amount"] (some "j") innerVisit

def inner := innerAt 14

def innerLocalsAt (d : Nat) := ["$row" ++ toString d,"q.payee","q.amount","j","first","total"]

/-- The name of the hidden cursor depends on nesting depth. Check
that it does not shadow a binding used by the scan invariant. -/
abbrev Safe (d : Nat) : Prop :=
  rowSafe d 0 ["q.payee","q.amount"] (some "j") innerVisit = true ∧
  "p.payee" ∉ innerLocalsAt d ∧ "i" ∉ innerLocalsAt d ∧
  "first" ≠ "$row" ++ toString d ∧ "total" ≠ "$row" ++ toString d

private def Holds (d : Nat) (start : Frame) (e : Env) (s : Sink) (a : Bool × Word) : Prop :=
  e "first" = flag a.1 ∧ e "total" = a.2 ∧ s = start.sink ∧
    ∀ key, key ∉ innerLocalsAt d → e key = start.env key

private def step (target : Word) (i : Nat) (a : Bool × Word) (j : Nat) (p : Word × Word) :
    (Bool × Word) × Bool :=
  if target = p.1 then
    if j < i then ((false,a.2),true) else ((a.1,a.2+p.2),false)
  else (a,false)

open scoped Fold.Steps in
private theorem visit (d : Nat) (safe : Safe d) (rs : Readers) (start : Frame) (i : Nat) (inside : i < 2^32)
    (index : start.env "i" = BitVec.ofNat 32 i) :
    ImplementsRows rs ["q.payee","q.amount"] (some "j") innerVisit fields
      (Holds d start) (step (start.env "p.payee") i) := by
  rintro f ⟨first,sum⟩ j ⟨key,x⟩ small live ⟨one,total,sink,keep⟩
  have target := keep "p.payee" safe.2.1
  have current := (keep "i" safe.2.2.1).trans index
  have earlier : BitVec.ofNat 32 j < BitVec.ofNat 32 i ↔ j < i := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small,
      Nat.mod_eq_of_lt inside]
  dsimp only at one total
  by_cases eq : start.env "p.payee" = key
  case' pos => by_cases prior : j < i
  all_goals
    first
    | have lt := earlier.mpr prior
    | have le := BitVec.not_lt.mp (mt earlier.mp prior)
    | have miss := Ne.symm eq
    simp [Holds,step,bindRow,fields,innerVisit,flag, *]
    intro k outside
    have orig := keep k outside
    simp [innerLocalsAt] at outside
    simp [outside,orig]

private theorem pairs (target : Word) (i : Nat) (xs : List (Word × Word)) (j : Nat)
    (sum : Word) (fit : j*2 + (xs.flatMap fields).length < 2^32) :
    let a := foldRows (step target i) j (true,sum) xs
    a.1 = firstAt target (pos i) (BitVec.ofNat 32 (j*2)) (xs.flatMap fields) ∧
    (a.1 = true → a.2 = sum + amount target (xs.flatMap fields)) := by
  induction xs generalizing j sum with
  | nil => simp [foldRows,firstAt,Payout.Batch.amount]
  | cons p xs ih =>
    obtain ⟨key,x⟩ := p
    simp only [List.flatMap_cons,fields,List.cons_append,List.nil_append,List.length_cons] at fit
    have next : BitVec.ofNat 32 (j*2) + 1 + 1 = BitVec.ofNat 32 ((j+1)*2) := by
      change _ + BitVec.ofNat 32 1 + BitVec.ofNat 32 1 = _
      rw [BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat, show j*2+1+1 = (j+1)*2 by omega]
    have prev : BitVec.ofNat 32 (j*2) < pos i ↔ j < i := by
      rw [pos, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    have tail := fun v => ih (j+1) v (by omega)
    simp only [List.flatMap_cons,fields,List.cons_append,List.nil_append,firstAt,next,
      Payout.Batch.amount]
    by_cases eq : target = key
    · by_cases early : j < i
      · simp [foldRows,step,eq,early,prev]
      · simpa [foldRows,step,eq,early,prev,BitVec.add_assoc]
          using tail (sum+x)
    · have miss : (target == key) = false := by simp [eq]
      simpa [foldRows,step,eq,miss] using tail sum

private theorem hidden (d : Nat) (safe : Safe d) (start s : Frame) (x : Word) (v : Bool × Word)
    (h : Holds d start s.env s.sink v) : Holds d start (s.write ("$row" ++ toString d) x).env s.sink v := by
  refine ⟨?_,?_,h.2.2.1,?_⟩
  · simpa only [Frame.env_write,ite_eq_right safe.2.2.2.1] using h.1
  · simpa only [Frame.env_write,ite_eq_right safe.2.2.2.2] using h.2.1
  · intro k outside
    have ne : k ≠ ("$row" ++ toString d) := fun eq => outside (eq ▸ List.mem_cons_self)
    rw [Frame.env_write,ite_eq_right ne]
    exact h.2.2.2 k outside

/-- A duplicate can short-circuit the scan. A first occurrence receives
the full sum. Neither outcome disturbs the outer scan or the output. -/
theorem inner_scanAt (d : Nat) (safe : Safe d) (batch : List Word) (f : Frame) (j : Nat) {xs : List (Word × Word)}
    (fit : batch.length < 2^32) (packed : batch = xs.flatMap fields) (inside : j < 2^32)
    (index : f.env "i" = BitVec.ofNat 32 j) (live : f.stopped = false)
    (first : f.env "first" = 1) (zero : f.env "total" = 0) :
    let t := exec [batch] (innerAt d) f
    t.env "first" = flag (firstAt (f.env "p.payee") (pos j) 0 batch) ∧
    (t.env "first" = 1 → t.env "total" = amount (f.env "p.payee") batch) ∧
    t.sink = f.sink ∧ t.cursors = f.cursors ∧ t.stopped = false ∧
    ∀ key, key ∉ innerLocalsAt d → t.env key = f.env key := by
  have init : Holds d f f.env f.sink (true,0) := ⟨first,zero,rfl,fun _ _ => rfl⟩
  obtain ⟨⟨mark,sum,sink,keep⟩,cursors,done⟩ :=
    scannedRows (visit d safe [batch] f j inside index) d 0 xs packed fit
      (by decide +kernel) (fun _ => rfl) safe.1 (hidden d safe f) f live init
  obtain ⟨own,total⟩ := pairs (f.env "p.payee") j xs 0 0 (by simpa [← packed] using fit)
  rw [← packed] at own total
  refine ⟨mark.trans (congrArg flag own),?_,sink,cursors,done,keep⟩
  intro yes
  have eligible := mark.symm.trans yes
  simp [flag] at eligible
  exact sum.trans (by simpa using total eligible)

end Lorenz.Library.Allowance.Records
