import Proofs.OwnedFrame
import Lorenz.Stable

/-! A width denial never asks for memory. A retry can record one refusal
and still deliver a successful frame. The audit log distinguishes both. -/
namespace Lorenz.Library.OwnedFrame
open Store Path

private def quiet (v : Sum α β) : List Event := v.elim (fun _ => []) (fun _ => [])

private def logAttempt (read : α → Stream.Readers) (b : Buffer) (payload : α) (s : Nat) :
    List Event :=
  let f := Frames.encoder.provider
  let p := plan f read b payload
  let events := p.1.elim
    (fun pack =>
      let op := Op.request 4096
      let room := p.2.cells.remaining s
      let r := sem op pack.1 room
      (observe op pack.1 room r).toList ++ quiet (distribute r.1 pack.2))
    (fun _ => [])
  events ++ quiet (attempt f read b payload s).1

private def logRetry (x : Payload) (s : Nat) : List Event :=
  let log := logAttempt (fun v : Word × Buffer × Unit =>
    [v.2.1.data]) x.1 (BitVec.ofNat 32 x.1.spare,x.2) s
  log ++ (second x s).1.elim (fun y => [.drop y.2.1]) (fun y => [.drop y.1])

private def events (x : Buffer) (free : Nat) : List Event :=
  let s := setup.cells.remaining free
  let log := logAttempt (fun v : Word × Saved × Buffer × Unit =>
    [v.2.2.1.data]) .empty (0,⟨0⟩,x,()) s
  let r := first x s
  log ++ r.1.elim (fun y => [.drop y.2.2.1])
    (fun y => logRetry y.2 ((release 1).cells.remaining (r.2.cells.remaining s)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem checkedLog : ∀ (x : Buffer) (s : Nat),
    program.history sem observe (x,()) s = events x s := by kernel_rfl

private theorem quiet_nil (v : Sum α β) : quiet v = [] := by cases v <;> rfl

private theorem logAttempt_eq (read : α → Stream.Readers) (x : α) (s : Nat) (xs : List Word)
    (h : read x = [xs]) :
    logAttempt read .empty x s =
    let m := (Frames.frame xs).length
    if 4096 < m then [] else if m ≤ s then [.ready m] else [.refused m (m - s)] := by
  let m := (Frames.frame xs).length
  have keep (q : Nat) : (Usage.tick q).cells.remaining s = s := by
    simp [Usage.tick, Demand.remaining, Demand.zero]
  simp only [logAttempt, plan, quiet_nil, List.append_nil, h, pass_result, Usage.zero_seq, keep]
  by_cases large : 4096 < m
  · have no : ¬(m ≤ 4096 ∧ m < 2^32) := by omega
    rw [ite_eq_right no, ite_eq_left large]
    rfl
  · have fits : m ≤ 4096 := by omega
    have pos : 0 < m := by unfold m; rw [Frames.wire_length]; omega
    have inside : m ≤ 4096 ∧ m < 2^32 := by omega
    simp only [m, ite_eq_left inside, ite_eq_right large, Sum.elim_inl, reserve_eq m s pos fits,
      observe, BitVec.toNat_ofNat, Nat.mod_eq_of_lt inside.2, Nat.min_eq_left fits]
    split <;> simp [Buffer.required, Buffer.empty, Buffer.ofList, Frames.wire_length]

private theorem logRetry_eq (xs : List Word) (s : Nat) :
    logRetry (.empty,.ofList xs,()) s =
    let m := (Frames.frame xs).length
    if 4096 < m then [.drop .empty]
    else if m ≤ s then [.ready m,.drop (.ofList xs)]
    else [.refused m (m-s),.drop .empty] := by
  unfold logRetry
  rw [logAttempt_eq _ _ _ xs, second_eq] <;> try rfl
  dsimp only
  split <;> (try split) <;> rfl

def log (xs : List Word) (free : Nat) : List Event :=
  let m := xs.length + xs.count 0 + 2
  let s := free - 2
  if 4096 < m then [.drop .empty]
  else if m ≤ s then [.ready m, .drop (.ofList xs)]
  else if m ≤ s+1 then [.refused m (m-s), .ready m, .drop (.ofList xs)]
  else [.refused m (m-s), .refused m (m-(s+1)), .drop .empty]

theorem history (xs : List Word) (free : Nat) :
    program.history sem observe (.ofList xs,()) free = log xs free := by
  simp only [checkedLog, events]
  rw [logAttempt_eq _ _ _ xs] <;> try rfl
  simp only [setup_remaining, first_eq, Frames.wire_length, log]
  split
  · rename_i over
    simp only [Sum.elim_inr, planned_remaining, refund, logRetry_eq, Frames.wire_length, ite_eq_left over]
    rfl
  · rename_i inside
    split
    · rfl
    · simp only [Sum.elim_inr, refused_remaining, refund, logRetry_eq, Frames.wire_length, ite_eq_right inside]
      split <;> rfl

theorem refusal_count (xs : List Word) (free : Nat) :
    (program.history sem observe (.ofList xs,()) free).countP (!·.clear) =
    let m := xs.length + xs.count 0 + 2
    if 4096 < m then 0 else if m + 2 ≤ free then 0 else if m + 1 ≤ free then 1 else 2 := by
  simp only [history, log, first_room, retry_room]
  split <;> (try split) <;> (try split) <;> rfl

/-- Once the empty wire and saved word fit, the two finite boundaries
are exactly one cell apart. Cost and admission may change at either one. -/
theorem boundary (xs : List Word) (free : Nat) (room : 2 ≤ free) :
    (jump (program.history sem observe (.ofList xs,()) free)).map (free + ·) =
    let m := xs.length + xs.count 0 + 2
    if 4096 < m then none else if m + 2 ≤ free then none
    else if m + 1 ≤ free then some (m + 2) else some (m + 1) := by
  simp only [history, log, first_room, retry_room]
  split <;> (try split) <;> (try split) <;> simp [jump] at * <;> omega

end Lorenz.Library.OwnedFrame
