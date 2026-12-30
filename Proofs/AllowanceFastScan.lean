import Proofs.AllowanceFastSource

/-!
# A pair cursor for the inner payment scan

Field zero expects an ID. Fields one and two consume an amount, skipping
or adding it respectively. Only the amount visit advances the cursor.
An earlier matching ID stops the scan before it consumes another amount.
-/
namespace Lorenz.Library.Allowance.Fast
open Lorenz.Stream Lorenz.Stream.Fold Scalar Payout.Batch

def batchVisit : Block := kernel_block ((Payout.bodies 0 "y" producerBody).headD .skip)

theorem visits : Payout.bodies 0 "y" producerBody = [batchVisit] := rfl

def locals := ["cursor","first","field","sum","y"]

private structure Acc where
  cursor : Word
  field : Word
  first : Bool
  sum : Word

private def advance (target pos : Word) (a : Acc) (y : Word) : Acc × Bool :=
  if a.field = 0 then
    if target ≠ y then ({a with field := 1},false)
    else if a.cursor < pos then ({a with first := false},true)
    else ({a with field := 2},false)
  else (⟨a.cursor + 2,0,a.first,if a.field = 2 then a.sum + y else a.sum⟩,false)

private def Represents (start : Frame) (e : Env) (s : Sink) (a : Acc) : Prop :=
  e "cursor" = a.cursor ∧ e "field" = a.field ∧ e "first" = flag a.first ∧
  e "sum" = a.sum ∧ s = start.sink ∧ ∀ key, key ∉ locals → e key = start.env key

open scoped Fold.Steps in
private theorem visit_step (rs : Readers) (start : Frame) :
    ImplementsUntil rs "y" batchVisit (Represents start)
      (advance (start.env "x") (start.env "position")) := by
  rintro f ⟨c,field,first,total⟩ y k active ⟨cursor,phase,flagFirst,sum,sink,keep⟩
  have target := keep "x" (by decide)
  have pos := keep "position" (by decide)
  dsimp only at cursor phase flagFirst sum
  by_cases key : field = 0#32
  all_goals
    first
    | have _ : field = 0#32 := key
      by_cases same : start.env "x" = y <;> by_cases earlier : c < start.env "position"
    | by_cases add : field = 2#32
  all_goals
    simp [batchVisit,Represents,advance,flag, *]
    intro name outside
    have orig := keep name outside
    simp [locals] at outside
    simp [outside,orig]

/-- The cursor is the offset of a key and moves by two after each whole
pair. A lone final key can disqualify an occurrence but adds no amount. -/
private theorem pairs (target pos : Word) (xs : List Word) (c sum : Word) :
    let t := foldUntil (advance target pos) ⟨c,0,true,sum⟩ xs
    t.first = firstAt target pos c xs ∧
      (t.first = true → t.sum = sum + amount target xs) := by
  match xs with
  | [] => simp [foldUntil,firstAt,Payout.Batch.amount]
  | [key] =>
    by_cases same : target = key <;> by_cases earlier : c < pos <;>
      simp [foldUntil,advance,firstAt,Payout.Batch.amount,same,earlier]
  | key :: x :: rest =>
    have ih := pairs target pos rest (c+1+1)
    by_cases same : target = key
    · by_cases earlier : c < pos
      · simp [foldUntil,advance,firstAt,same,earlier]
      · simpa [foldUntil,advance,firstAt,Payout.Batch.amount,same,earlier,BitVec.add_assoc] using ih (sum + x)
    · have miss : (target == key) = false := by simp [same]
      simpa [foldUntil,advance,firstAt,Payout.Batch.amount,same,miss,BitVec.add_assoc] using ih sum

theorem batch_visit : Inner "field" batchVisit := by
  intro batch f live cursor field first sum
  have init : Represents f f.env f.sink ⟨0,0,true,0⟩ :=
    ⟨cursor,field,first,sum,rfl,fun _ _ => rfl⟩
  obtain ⟨⟨_,_,flagged,total,sink,others⟩,cur,active⟩ :=
    scannedUntil (visit_step [batch] f) 0 f 0 live init
  obtain ⟨eligible,added⟩ := pairs (f.env "x") (f.env "position") batch 0 0
  refine ⟨flagged.trans (congrArg flag eligible),?_,sink,cur,active,others⟩
  intro own
  have present := flagged.symm.trans own
  simp [flag] at present
  exact total.trans ((added present).trans (BitVec.zero_add _))

end Lorenz.Library.Allowance.Fast
