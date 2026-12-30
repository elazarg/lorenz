import Proofs.PayoutSource

/-! The first complete policy record for the current payee wins.
The two providers encode the pending comparison in different registers. -/
namespace Lorenz.Library.Payout
open Named Lorenz.Stream Lorenz.Stream.Fold Scalar

/-- An unmatched final key has no corresponding cap. -/
def firstCap (target : Word) : List Word → Option Word
  | key :: cap :: rest => if target == key then some cap else firstCap target rest
  | _ => none

/-- A pending comparison means the next word will be a cap. -/
private abbrev State := Option Bool × Word

private def next (target : Word) (s : State) (x : Word) : State × Bool :=
  match s.1 with
  | none => (⟨some (target == x),s.2⟩,false)
  | some false => (⟨none,s.2⟩,false)
  | some true => (⟨some true,x⟩,true)

private theorem pairs (target start : Word) (xs : List Word) :
    (foldUntil (next target) (none,start) xs).2 = (firstCap target xs).getD start := by
  match xs with
  | [] => rfl
  | [_] => rfl
  | key :: cap :: rest =>
    cases h : target == key <;> simp [firstCap, foldUntil, next, h]
    exact pairs target start rest

/-- Only the original scan uses the earlier batch comparison register. -/
def localNames (fast : Bool) :=
  ["y","field","cap"] ++ if fast then [] else ["same"]

private def Represents (fast : Bool) (start : Frame) (e : Env) (s : Sink) (state : State) : Prop :=
  e "cap" = state.2 ∧
  (match state.1 with
  | none => e "field" = 0
  | some same =>
    if fast then e "field" = 1 + flag same
    else e "field" = 1 ∧ e "same" = flag same) ∧
  s = start.sink ∧ ∀ key, key ∉ localNames fast → e key = start.env key

open scoped Fold.Steps in
private theorem visit_step (rs : Readers) (fast : Bool) (start : Frame) :
    ImplementsUntil rs "y" (visit fast) (Represents fast start) (next (start.env "x")) := by
  rintro f ⟨phase,cap⟩ y k active ⟨old,field,sink,keep⟩
  have target := keep "x" (by cases fast <;> decide)
  change f.env "cap" = cap at old
  cases fast <;> rcases phase with _ | (_ | _) <;> simp [flag] at field
  all_goals
    try obtain ⟨field,same⟩ := field
    simp [visit,Represents,next,flag, *]
    intro key outside
    have orig := keep key outside
    simp [localNames] at outside
    simp [outside, orig]

/-- A policy visit can change only its own locals. A miss preserves the
incoming cap, which is zero in the two payout callers. -/
def PolicyScan (fast : Bool) (body : Block) : Prop :=
  ∀ (batch policy : List Word) (f : Frame) (k : Nat),
    f.stopped = false → f.env "field" = 0 →
    let t := (((Block.scan (.each 1 "y") body).code [batch,policy]).run sem f k).1
    t.env "cap" = (firstCap (f.env "x") policy).getD (f.env "cap") ∧
    t.sink = f.sink ∧ t.cursors = f.cursors ∧ t.stopped = false ∧
    ∀ key, key ∉ localNames fast → t.env key = f.env key

theorem policy_visit (fast : Bool) : PolicyScan fast (visit fast) := by
  intro batch policy f k live ready
  have init : Represents fast f f.env f.sink (none,f.env "cap") :=
    ⟨rfl,ready,rfl,fun _ _ => rfl⟩
  obtain ⟨⟨cap,_,sink,others⟩,cursor,active⟩ :=
    scannedUntil (visit_step [batch,policy] fast f) 1 f k live init
  exact ⟨cap.trans (pairs _ _ policy),sink,cursor,active,others⟩

theorem policy (fast : Bool) :
    ∃ b, visits 1 (if fast then onceSource else source) = some [b] ∧ PolicyScan fast b :=
  ⟨_, policies fast, policy_visit fast⟩

end Lorenz.Library.Payout
