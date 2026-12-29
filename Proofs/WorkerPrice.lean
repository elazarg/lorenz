import Proofs.Worker

/-!
# The cost of each exit from the original Worker.send dispatch

The worker checks the quota first. A positive check keeps the one-cell
fee live through reservation. A failed resize returns its copy credit
before merging the fee back into the worker.
-/
namespace Lorenz.Library.Worker
open Static Named Store

/-- An exact receipt for the original provider, including the call frame.
The grant is the step peak. The net debit subtracts the returned credit. -/
def sendPrice (q : Quota "Calls") (b : Buffer) : Sum Job Job → Usage
  | .inl _ =>
    if b.spare = 0 then
      ⟨.ofGate (b.data.length + 9) 0, .ofGate (b.required 1 + 1) (b.cap + 1), ⟨1,0⟩⟩
    else ⟨.ofGate 9 0, .ofGate 1 1, ⟨1,0⟩⟩
  | .inr _ =>
    if q.balance = 0 then ⟨.ofGate 3 0, .zero, ⟨1,0⟩⟩
    else ⟨.ofGate (b.data.length + 7) b.data.length, .ofGate 1 1, ⟨1,0⟩⟩

/-- The exact sequencing in the source binding. The zero-cost wiring
around the reservation can be erased once its receipt is known valid. -/
private def raw (reserve : Usage) (tail : Nat) : Usage :=
  let before : Usage := ⟨.ofGate 3 0, .ofGate 1 0, .zero⟩
  let close : Usage := ⟨.ofGate tail 0, .ofGate 0 1, .zero⟩
  let decision := (Usage.zero.seq (.seq .zero reserve)).seq (.seq .zero close)
  ((Usage.zero.seq (before.seq decision)).seq .zero).invoke

private theorem raw_eq (u : Usage) (valid : u.Valid) (k : Nat) :
    raw u k =
      let before : Usage := ⟨.ofGate 3 0, .ofGate 1 0, .zero⟩
      let close : Usage := ⟨.ofGate k 0, .ofGate 0 1, .zero⟩
      (before.seq (u.seq close)).invoke := by
  simp only [raw, Usage.zero_seq]
  exact congrArg Usage.invoke (Usage.seq_zero
    (.seq (by simp [Usage.Valid]) (valid.seq (by simp [Usage.Valid]))))

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Check a continuation on the actual exported code. It sees both
the returned owner and its charge, including the outer dispatch. -/
private theorem checked : ∀ (q : Quota "Calls") (b : Buffer) (v : Word) (s : Nat)
    (Q : Sum Job Job → Usage → Prop),
    (send.api.bind send.provider send.accepted).code.transform Store.casesOf
      ((q,b),v,()) s (fun r => Q r.1.1 r.2) =
    let space := (Demand.ofGate 1 0).remaining s
    (q.split 1).elim (fun parts =>
      (b.reserve 1 space).elim
        (fun p => Q (.inl (parts.1, write p (fun _ => v))) (raw (b.reserveUsage 1 space) 2))
        (fun old => Q (.inr (parts.1.merge parts.2,old)) (raw (b.reserveUsage 1 space) 1)))
      (fun old => Q (.inr (old,b)) (Usage.tick 2).invoke) := by
  kernel_rfl

private theorem ready (q : Quota "Calls") (b : Buffer) (s : Nat) (job : Job)
    (fits : b.required 1 ≤ s) :
    raw (b.reserveUsage 1 s) 2 = sendPrice q b (.inl job) := by
  rw [raw_eq _ (b.reserve_valid 1 s)]
  by_cases room : b.data.length + 1 ≤ b.cap
  · have spare : b.spare ≠ 0 := by unfold Buffer.spare; omega
    simp only [Buffer.reserveUsage, sendPrice, room, spare, ite_true, ite_false]
    rfl
  · have full : b.spare = 0 := by unfold Buffer.spare; omega
    simp only [Buffer.required, room, ite_false] at fits
    simp [sendPrice, full, Buffer.required, Buffer.reserveUsage, room, fits,
      Usage.invoke, Usage.seq, Demand.zero, Demand.ofGate, Demand.seq] <;> omega

private theorem short (q : Quota "Calls") (b : Buffer) (s : Nat) (job : Job)
    (credit : 1 ≤ q.balance) (fails : s < b.required 1) :
    raw (b.reserveUsage 1 s) 1 = sendPrice q b (.inr job) := by
  rw [raw_eq _ (b.reserve_valid 1 s)]
  simp only [Buffer.required] at fails
  split at fails
  · omega
  · rename_i full
    simp [sendPrice, Nat.ne_of_gt credit, Buffer.reserveUsage, full, Nat.not_le.mpr fails,
      Usage.invoke, Usage.seq, Demand.zero, Demand.ofGate, Demand.seq] <;> omega

private theorem price_eq (q : Quota "Calls") (b : Buffer) (v : Word) (s : Nat) :
    let r := (send.api.bind send.provider send.accepted).code.run sem ((q,b),v,()) s
    r.2 = sendPrice q b r.1.1 := by
  refine Prog.transform_sound Store.casesOf_sound (send.api.bind send.provider send.accepted).code
    ((q,b),v,()) s (fun r => r.2 = sendPrice q b r.1.1) ?_
  rw [checked q b v s (fun out u => u = sendPrice q b out)]
  cases splitEq : q.split 1 with
  | inl parts =>
    obtain ⟨rest,part⟩ := parts
    have enough := (Quota.split_iff.mp splitEq).1
    apply b.reserve_cases 1 _
    · exact fun _ fits _ => ready q b _ _ fits
    · exact fun fails => short q b _ _ enough fails
  | inr old =>
    have empty : q.balance = 0 := by have := (Quota.refused_iff.mp splitEq).1; omega
    simp only [Sum.elim_inr, sendPrice, empty, ite_true]
    rfl

/-- The functional law and the per-exit charge hold for the same run. -/
theorem send_receipt (q : Quota "Calls") (b : Buffer) (v : Word) (s : Nat) :
    let r := (send.body.selected .original).code.run sem ((q,b),v,()) s
    Outcome q b v s r.1.1 ∧ r.2 = sendPrice q b r.1.1 := by
  refine ⟨original ((q,b),v,()) s, ?_⟩
  have selected : (send.body.selected .original).code =
      (send.api.bind send.provider send.accepted).code := by
    rw [send.body.selection]
    exact (send.body.original send.accepted).symm
  rw [selected]
  exact price_eq q b v s

/-- The isolated public bill allows any conforming provider. -/
theorem send_bill : ∀ n, send.api.bill.budget n = ⟨n + 11, 2*n + 4, 1⟩ := by
  kernel_rfl

/-- The original worker needs two fewer steps even in the worst case. -/
theorem step_limit (q : Quota "Calls") (b : Buffer) (out : Sum Job Job) :
    (sendPrice q b out).steps.peak ≤ b.data.length + 9 := by
  cases out <;> simp only [sendPrice] <;> split <;> simp [Demand.ofGate] <;> omega

/-- With no credit the worker stops before reserving. An unsuccessful
resize instead needs the full copy grant, then returns the copy credit. -/
theorem refusal_steps (q : Quota "Calls") (b : Buffer) (old : Job) :
    let d := (sendPrice q b (.inr old)).steps
    d.peak = (if q.balance = 0 then 3 else b.data.length + 7) ∧
    d.net = (if q.balance = 0 then 3 else 7) := by
  simp only [sendPrice]
  split <;> simp [Demand.ofGate] <;> omega

/-- At the common step ceiling both refusals restore every cell and
the frame. With positive credit, admission requires the one free cell
for the fee even if the reservation itself will be refused. -/
theorem refusal_remaining (q : Quota "Calls") (b : Buffer) (s : Nat) (old : Job) :
    (sendPrice q b (.inr old)).remaining ⟨b.data.length + 9, s, 1⟩ =
      ⟨if q.balance = 0 then b.data.length + 6 else b.data.length + 2, s, 1⟩ := by
  simp only [sendPrice]
  split <;> simp [Usage.remaining, Demand.ofGate, Demand.zero, Demand.remaining] <;> omega

def sendLaw : send.api.ReceiptLaw := fun ((q,b),v,_) s r =>
  Worker.Outcome q b v s r.1.1 ∧ r.2 = sendPrice q b r.1.1

theorem originalPrice : send.assumesReceipt .original sendLaw := by
  rintro ⟨⟨q,b⟩,v,⟨⟩⟩ s
  exact send_receipt q b v s

end Lorenz.Library.Worker
