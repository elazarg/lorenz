import Proofs.WorkerPrice

/-! A budget that covers one delivery even when the primary refuses. -/
namespace Lorenz.Library.Failover
open Named Static Store Worker

def source : Named.Source := ⟨"failover.lorlib",
  [("worker.lorlib", Worker.source),
   ("failover.lorlib", include_str "../examples/quotas/failover.lorlib")]⟩

def failover := vproc "failover" from source

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Each resume evaluates the word argument once. Keep the zero-cost
wiring for the kernel equation, then simplify it for valid receipts. -/
private def staged (u : Usage) : Usage :=
  Usage.zero.seq ((Usage.tick 1).seq (.seq .zero ((Usage.zero.seq (u.seq .zero)).seq .zero)))

private def cost (first more : Usage) : Usage :=
  ((((staged first).seq (.seq .zero more)).seq .zero).seq .zero).invoke

/-- The outer dispatch is included by `checkReceipt`. Each nested
call still refers to the worker selected in the same environment. -/
private theorem checked : ∀ (env : Providers) (a b : Job) (v : Word) (s : Nat)
    (Q : Prog.Post failover.api.Output),
    failover.body.checkReceipt Eq env (a,b,v,()) s Q =
    send.callAt env (a,v,()) s (fun first => first.1.1.elim
      (fun next => Q ((.inl next, .inr b, ()), cost first.2 .zero))
      (fun old => send.callAt env (b,v,()) ((staged first.2).cells.remaining s)
        (fun second => second.1.1.elim
          (fun next => Q ((.inr old, .inl next, ()), cost first.2 (staged second.2)))
          (fun waiting => Q ((.inr old, .inr waiting, ()), cost first.2 (staged second.2)))))) := by
  kernel_rfl

/-- The primary can grow. It needs a separate block during the copy. -/
def direct (a : Job) : Usage :=
  ⟨.ofGate (a.2.data.length + 11) 0, .ofGate (a.2.required 1 + 1) (a.2.cap + 1), ⟨2,0⟩⟩

/-- A full primary can refuse after the copy gate. No copy is made,
so the caller can spend these returned steps on the backup. -/
def redirected (a : Job) : Usage :=
  let steps := if a.1.balance = 0 then Demand.ofGate 15 0
    else ⟨max (a.2.data.length + 9) 19, 19⟩
  ⟨steps, .ofGate 1 1, ⟨2,0⟩⟩

private theorem stage_eq (u : Usage) (valid : u.Valid) :
    staged u = (Usage.tick 1).seq u := by
  simp [staged, Usage.seq_zero valid]

private theorem cost_eq (u w : Usage) (first : u.Valid) (more : w.Valid) :
    cost u w = (((Usage.tick 1).seq u).seq w).invoke := by
  have valid := ((Usage.valid_tick 1).seq first).seq more
  simp only [cost, stage_eq u first, Usage.zero_seq, Usage.seq_zero valid]

private theorem price_valid (a : Job) (out : Sum Job Job) :
    (sendPrice a.1 a.2 out).Valid := by
  cases out <;> simp only [sendPrice] <;> split
  all_goals simp [Usage.Valid]; decide

private theorem direct_eq (a next : Job) (full : a.2.spare = 0) :
    cost (sendPrice a.1 a.2 (.inl next)) .zero = direct a := by
  have valid := price_valid a (.inl next)
  rw [cost_eq _ _ valid Usage.valid_zero, Usage.seq_zero ((Usage.valid_tick 1).seq valid)]
  simp [sendPrice, full, direct, Usage.invoke, Usage.seq, Usage.tick, Demand.zero,
    Demand.ofGate, Demand.seq] <;> omega

private theorem restored (a old : Job) (s : Nat) :
    (staged (sendPrice a.1 a.2 (.inr old))).cells.remaining s = s := by
  simp only [sendPrice]
  split <;> rfl

private theorem redirected_eq (a old b next : Job) (room : 1 ≤ b.2.spare) :
    cost (sendPrice a.1 a.2 (.inr old)) (staged (sendPrice b.1 b.2 (.inl next))) =
      redirected a := by
  have valid := price_valid b (.inl next)
  rw [stage_eq _ valid, cost_eq _ _ (price_valid a (.inr old)) ((Usage.valid_tick 1).seq valid)]
  simp only [sendPrice, redirected, Nat.ne_of_gt room, ite_false]
  split <;> simp [Usage.invoke, Usage.seq, Usage.tick, Demand.zero, Demand.ofGate, Demand.seq] <;>
    omega

abbrev Result := Sum Job Job × Sum Job Job × Unit

/-- Exactly one log gains the message and spends one credit. The
other worker is returned unchanged, including its spare capacity. -/
def Delivery (a b : Job) (v : Word) (s : Nat) : Result × Usage → Prop
  | ((.inl next, .inr other, _), u) =>
    Worker.Outcome a.1 a.2 v s (.inl next) ∧ other = b ∧ u = direct a
  | ((.inr old, .inl next, _), u) =>
    Worker.Outcome a.1 a.2 v s (.inr old) ∧
    Worker.Outcome b.1 b.2 v s (.inl next) ∧ u = redirected a
  | _ => False

def Ready (a b : Job) := a.2.spare = 0 ∧ 1 ≤ b.1.balance ∧ 1 ≤ b.2.spare

def law : failover.api.ReceiptLaw := fun (a,b,v,_) s r =>
  Ready a b → Delivery a b v s r

/-- Every selected implementation with the exact worker law can supply
both sends. The second sees the cells returned by the first. -/
theorem linked {env : Providers} (worker : send.assumesReceipt env sendLaw) :
    (failover.body.linked env).realizesReceipt law := by
  refine failover.certifyReceiptAt ?_
  rintro ⟨(a : Job),(b : Job),(v : Word),⟨⟩⟩ s
  rw [checked]
  refine send.useReceiptAt worker ?_
  rintro ⟨⟨next | old,⟨⟩⟩,u⟩ ⟨first,charge⟩
  all_goals dsimp only at charge; subst u
  · intro ready
    exact ⟨first,rfl,direct_eq a next ready.1⟩
  · simp only [Sum.elim_inr]
    erw [restored a old s]
    refine send.useReceiptAt worker ?_
    rintro ⟨⟨next | waiting,⟨⟩⟩,u⟩ ⟨second,charge⟩
    all_goals dsimp only at charge; subst u
    · intro ready
      exact ⟨first,second,redirected_eq a old b next ready.2.2⟩
    · rintro ⟨_,credit,room⟩
      obtain ⟨_,short⟩ := second
      have space : b.2.required 1 = 0 := by
        unfold Buffer.spare at room
        unfold Buffer.required
        exact ite_eq_left (by omega)
      omega

def budget (a : Job) (s : Nat) : Budget := ⟨a.2.data.length + 11, s, 2⟩

private theorem Delivery.debit {a b : Job} {v : Word} {s : Nat} {r : Result × Usage}
    (h : Delivery a b v s r) (paid : Nat)
    (balance : (layout failover.api.results).measure.units r.1 "Calls" + paid =
      (layout failover.api.params).measure.units (a,b,v,()) "Calls") : paid = 1 := by
  rcases r with ⟨⟨(next|old), (other|waiting), _⟩, u⟩ <;> simp only [Delivery] at h
  · obtain ⟨first,same,_⟩ := h
    subst waiting
    obtain ⟨_,_,used,_⟩ := first
    change next.1.balance + 0 + (b.1.balance + 0 + 0) + paid =
      a.1.balance + 0 + (b.1.balance + 0 + (0 + 0)) at balance
    omega
  · obtain ⟨⟨rfl,_⟩,second,_⟩ := h
    obtain ⟨_,_,used,_⟩ := second
    change a.1.balance + 0 + (other.1.balance + 0 + 0) + paid =
      a.1.balance + 0 + (b.1.balance + 0 + (0 + 0)) at balance
    omega

/-- The trace contains a single paid unit, even if both workers ran. -/
theorem charged_once {env : Providers} (worker : send.assumesReceipt env sendLaw)
    (a b : Job) (v : Word) (s : Nat) (ready : Ready a b) :
    Ledger.total Ledger.spend "Calls"
      ((failover.body.linked env).code.history sem observe (a,b,v,()) s) = 1 :=
  (linked worker (a,b,v,()) s ready).debit _
    ((failover.body.linked env).conserves (a,b,v,()) s "Calls")

theorem redirected_fits_iff (a : Job) (s : Nat) (space : 1 ≤ s) :
    (redirected a).Fits (budget a s) ↔
      (if a.1.balance = 0 then 4 else 8) ≤ a.2.data.length := by
  simp only [Usage.Fits, budget, redirected]
  split <;> simp [Demand.ofGate] <;> omega

/-- The successful primary sets the common budget. The failed copy
gate and the fallback both fit once the primary has eight messages. -/
theorem Delivery.fits {a b : Job} {v : Word} {s : Nat} {r : Result × Usage}
    (h : Delivery a b v s r) (long : 8 ≤ a.2.data.length) (space : 1 ≤ s) :
    r.2.Fits (budget a s) := by
  rcases r with ⟨⟨(next|old), (other|waiting), _⟩, u⟩ <;> simp only [Delivery] at h
  · obtain ⟨first,_,rfl⟩ := h
    obtain ⟨_,room,_⟩ := first
    simp [Usage.Fits, budget, direct, Demand.ofGate]
    omega
  · obtain ⟨_,_,rfl⟩ := h
    exact (redirected_fits_iff a s space).mpr (by split <;> omega)

theorem admitted {env : Providers} (worker : send.assumesReceipt env sendLaw)
    (a b : Job) (v : Word) (s : Nat) (ready : Ready a b)
    (long : 8 ≤ a.2.data.length) (space : 1 ≤ s) :
    let p := (failover.body.linked env).code
    let r := p.run sem (a,b,v,()) s
    p.admit sem (a,b,v,()) (budget a s) = some r ∧ Delivery a b v s r := by
  have done := linked worker (a,b,v,()) s ready
  exact ⟨(Prog.admit_iff Store.valid _ _ _ _).mpr ⟨rfl, done.fits long space⟩,done⟩

theorem original (a b : Job) (v : Word) (s : Nat) (ready : Ready a b)
    (long : 8 ≤ a.2.data.length) (space : 1 ≤ s) :
    let p := (failover.body.selected .original).code
    let r := p.run sem (a,b,v,()) s
    p.admit sem (a,b,v,()) (budget a s) = some r ∧ Delivery a b v s r := by
  rw [failover.body.selection]
  exact admitted originalPrice a b v s ready long space

/-- The public bill uses the primary's seven-step refusal bound. It
covers all conforming workers at the combined input size. -/
theorem bill : ∀ n, failover.api.bill.budget n = ⟨n + 21, 2*n + 7, 2⟩ := by
  kernel_rfl

end Lorenz.Library.Failover
