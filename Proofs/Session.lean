import Proofs.Worker

/-!
# What a sequence of payments buys

Each attempt may choose a new provider and free-cell count. Feed the
returned job to the next call and concatenate the actual event logs.
The accepted list records left exits only. No property of the selected
implementation or the size of its allocation is assumed.
-/
namespace Lorenz.Library.Worker
open Named Static Store

def start := vproc "start" from source
def stop := vproc "stop" from source

structure Attempt where
  provider : send.api.Implementation
  word : Word
  free : Nat

def Attempt.result (r : Attempt) (j : Job) : Sum Job Job :=
  (r.provider.code.run sem (j,r.word,()) r.free).1.1

def Attempt.events (r : Attempt) (j : Job) : List Event :=
  r.provider.code.history sem observe (j,r.word,()) r.free

structure Session where
  job : Job
  accepted : List Word
  events : List Event

def deliver (j : Job) : List Attempt → Session
  | [] => ⟨j, [], []⟩
  | r :: rs =>
    match r.result j with
    | .inl next =>
      let rest := deliver next rs
      ⟨rest.job, r.word :: rest.accepted, r.events j ++ rest.events⟩
    | .inr next =>
      let rest := deliver next rs
      ⟨rest.job, rest.accepted, r.events j ++ rest.events⟩

/-- The order of the accepted messages, the exact stored words,
the event log and the returned quota agree. Having spare room and
credit guarantees progress, even across changes of provider. -/
structure Agrees (j : Job) (rs : List Attempt) (out : Session) : Prop where
  order : out.accepted.Sublist (rs.map Attempt.word)
  data : out.job.2.data = j.2.data ++ out.accepted
  paid : Ledger.total Ledger.spend "Calls" out.events = out.accepted.length
  credit : out.job.1.balance + out.accepted.length = j.1.balance
  room : j.2.spare - out.accepted.length ≤ out.job.2.spare
  progress : min j.1.balance (min j.2.spare rs.length) ≤ out.accepted.length

theorem deliver_agrees (j : Job) (rs : List Attempt) : Agrees j rs (deliver j rs) := by
  induction rs generalizing j with
  | nil => constructor <;> simp [deliver]
  | cons r rs ih =>
    have step : PublicOutcome j.1 j.2 r.word (r.result j)
        (Ledger.total Ledger.spend "Calls" (r.events j)) :=
      publicOutcome r.provider j.1 j.2 r.word r.free
    rw [deliver]
    cases eq : r.result j with
    | inl next =>
      rw [eq] at step
      obtain ⟨cost,credit,data,room⟩ := step
      obtain ⟨order,words,paid,left,space,progress⟩ := ih next
      constructor
      · exact order.cons_cons r.word
      · simp [words,data]
      · simp [cost,paid,Nat.add_comm]
      · simp only [List.length_cons]
        omega
      · simp only [List.length_cons]
        omega
      · simp only [List.length_cons]
        omega
    | inr next =>
      rw [eq] at step
      obtain ⟨cost,rfl,empty⟩ := step
      obtain ⟨order,words,paid,left,space,_⟩ := ih j
      refine ⟨order.cons r.word,words,?_,left,space,?_⟩
      · simp [cost,paid]
      · simp only [List.length_cons]
        omega

section Boundaries
open Fact

private def packed (j : Job) : Tree :=
  .pair (.pair (.atom j.1.balance) (bufferSize.view j.2)) (.atom 0)

private def unpacked (j : Job) : Tree :=
  .pair (.atom j.1.balance) (.pair (bufferSize.view j.2) (.atom 0))

private theorem unchanged (j next : Job) (cost : Nat) (paid : cost = 0)
    (credit : next.1.balance = j.1.balance) (room : next.2.spare = j.2.spare)
    (data : next.2.data = j.2.data) : next = j ∧ cost = 0 :=
  ⟨Prod.ext (congrArg (Quota.mk (tag := "Calls")) credit) (sameBuffer data room), paid⟩

private theorem beginFacts (j next : Job) (cost : Nat)
    (facts : Satisfies start.api.clauses (unpacked j) (packed next))
    (balance : next.1.balance + 0 + 0 + cost = j.1.balance + (0 + 0)) :
    next = j ∧ cost = 0 := by
  rw [lorenz_clauses start] at facts
  simp [Satisfies,unpacked,packed,bufferSize,Clause.Holds,Guard.Met,Clause.Guarantee,
    Term.eval,Tree.get,locate,Sequence.matchesAt,Sequence.start,evalWords,fitsWords] at facts
  obtain ⟨_,_,_,_,_,_,data⟩ := facts
  exact unchanged j next cost (by omega) (by omega) (by omega) data

private theorem endFacts (j next : Job) (cost : Nat)
    (facts : Satisfies stop.api.clauses (packed j) (unpacked next))
    (balance : next.1.balance + (0 + 0) + cost = j.1.balance + 0 + 0) :
    next = j ∧ cost = 0 := by
  rw [lorenz_clauses stop] at facts
  simp [Satisfies,unpacked,packed,bufferSize,Clause.Holds,Guard.Met,Clause.Guarantee,
    Term.eval,Tree.get,locate,Sequence.matchesAt,Sequence.start,evalWords,fitsWords] at facts
  obtain ⟨_,_,_,_,_,_,data⟩ := facts
  exact unchanged j next cost (by omega) (by omega) (by omega) data

end Boundaries

def launch (f : start.api.Implementation) (s : Nat) (j : Job) : Job :=
  (f.code.run sem (j.1,j.2,()) s).1.1

def cancel (f : stop.api.Implementation) (s : Nat) (j : Job) : Job :=
  let result := (f.code.run sem (j,()) s).1
  (result.1,result.2.1)

theorem launch_ok (f : start.api.Implementation) (s : Nat) (j : Job) :
    launch f s j = j ∧
      Ledger.total Ledger.spend "Calls" (f.code.history sem observe (j.1,j.2,()) s) = 0 :=
  beginFacts j (launch f s j) _ (f.facts (j.1,j.2,()) s) (f.conserves (j.1,j.2,()) s "Calls")

theorem cancel_ok (f : stop.api.Implementation) (s : Nat) (j : Job) :
    cancel f s j = j ∧ Ledger.total Ledger.spend "Calls" (f.code.history sem observe (j,()) s) = 0 :=
  endFacts j (cancel f s j) _ (f.facts (j,()) s) (f.conserves (j,()) s "Calls")

/-- Start, send the requests, then cancel and recover both owners.
The event log includes all three stages and may contain other events. -/
def exchange (a : start.api.Implementation) (z : stop.api.Implementation)
    (first last : Nat) (j : Job) (rs : List Attempt) : Session :=
  let out := deliver (launch a first j) rs
  ⟨cancel z last out.job, out.accepted, a.code.history sem observe (j.1,j.2,()) first ++
    out.events ++ z.code.history sem observe (out.job,()) last⟩

theorem exchange_agrees (a : start.api.Implementation) (z : stop.api.Implementation)
    (first last : Nat) (j : Job) (rs : List Attempt) :
    Agrees j rs (exchange a z first last j rs) := by
  have law := deliver_agrees j rs
  have startOK := launch_ok a first j
  have stopOK := cancel_ok z last (deliver j rs).job
  simp only [exchange,startOK.1,stopOK.1]
  exact ⟨law.order,law.data,by simp [startOK.2,stopOK.2,law.paid],
    law.credit,law.room,law.progress⟩

/-- Reserving one slot and delegating one credit per request suffices
to receive the full ordered sequence and pay exactly once per message. -/
theorem exchange_all (a : start.api.Implementation) (z : stop.api.Implementation)
    (first last : Nat) (j : Job) (rs : List Attempt)
    (credit : rs.length ≤ j.1.balance) (room : rs.length ≤ j.2.spare) :
    let out := exchange a z first last j rs
    out.job.2.data = j.2.data ++ rs.map Attempt.word ∧
      Ledger.total Ledger.spend "Calls" out.events = rs.length ∧
      out.job.1.balance + rs.length = j.1.balance := by
  have h := exchange_agrees a z first last j rs
  have same := h.order.eq_of_length_le (by
    rw [List.length_map]
    simpa [Nat.min_eq_right room, Nat.min_eq_right credit] using h.progress)
  simpa [same] using And.intro h.data (And.intro h.paid h.credit)

end Lorenz.Library.Worker
