import Lorenz.Proof

open Lorenz Lorenz.Static Lorenz.Named Lorenz.Store

namespace Lorenz.Settlement

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

def fast := vproc "offer" from (include_str "fast.lorlib")
def slow := vproc "offer" from (include_str "slow.lorlib")

def fastRun (b : Buffer) (x : Word) (s : Nat) : (Sum Buffer Buffer × Unit) × Usage :=
  fast.receipt (b,x,()) s

theorem slow_accepted : fast.api.accepts slow.provider = true := by decide +kernel

def slowRun (b : Buffer) (x : Word) (s : Nat) : (Sum Buffer Buffer × Unit) × Usage :=
  (fast.api.bind slow.provider slow_accepted).code.run sem (b,x,()) s

theorem quick_no :
    (fun b s => fastRun b 0 s) = fun b _ => ((.inr b,()),(Usage.tick 2).invoke) := by kernel_rfl

theorem slow_no :
    (fun b s => slowRun b 0 s) = fun b _ => ((.inr b,()),⟨Demand.ofGate 14 0,Demand.ofGate 1 1,Demand.ofGate 1 1⟩) := by kernel_rfl

def OnlyMiss : fast.api.Law := fun (_,w,_) _ (out,_) => out.isRight = true → w = (0 : Word)

theorem exits : fast.api.certifies OnlyMiss fast.provider := by
  apply fast.certify
  rintro ⟨(b : Buffer),(w : Word),_⟩ s
  lorenz_cases
  split
  · rename_i h
    intro _
    exact BitVec.toNat_eq.mpr h
  · intro h
    contradiction

theorem cheap_refusal (b : Buffer) (w : Word) (s : Nat)
    (miss : (fastRun b w s).1.1.isRight = true) :
    (fastRun b w s).1.1 = .inr b ∧ (fastRun b w s).2.steps = Demand.ofGate 3 0 := by
  have zero : w = 0 := fast.satisfies exits (b,w,()) s miss
  subst w
  rw [show fastRun b 0 s = _ from congrFun (congrFun quick_no b) s]
  exact ⟨rfl, rfl⟩

/-- Retain the ordinary call grant. A bound on its net debit after
accounting for potential can fund a continuation on that exit. -/
theorem withinGrant {before middle after grant extra : Nat} {debit : Int}
    {call next : Demand}
    (paid : Funded before middle call (.ofGate grant 0))
    (exit : call.net + middle ≤ (before : Int) + debit)
    (cont : Funded middle after next (.ofGate extra 0))
    (canPay : debit + extra ≤ grant) :
    Funded before after (call.seq next) (.ofGate grant 0) := by
  have receipt : Funded before middle call ⟨grant,debit⟩ := ⟨paid.1,exit⟩
  exact (receipt.seq cont).weaken (by
    simp only [Demand.Le, Demand.seq, Demand.ofGate]
    omega)

def phi (out : Sum Buffer Buffer) := out.elim (fun b => b.stock.phi) (fun b => b.stock.phi)

def Refund (b : Buffer) (out : Sum Buffer Buffer) (charge : Demand) : Prop :=
  out.isRight = true → charge.net + phi out ≤ (b.stock.phi : Int) + 3

def law : fast.api.ReceiptLaw :=
  fun (b,_,_) _ ((out,_),usage) => Refund b out usage.steps

theorem certified : fast.api.certifiesReceipt law fast.provider := by
  apply fast.certifyReceipt
  rintro ⟨(b : Buffer),(w : Word),u⟩ s
  cases u
  change Refund b (fastRun b w s).1.1 (fastRun b w s).2.steps
  intro h
  obtain ⟨same,cost⟩ := cheap_refusal b w s h
  rw [same,cost]
  change (3 : Int) + b.stock.phi ≤ (b.stock.phi : Int) + 3
  omega

theorem slower : ¬ fast.api.certifiesReceipt law slow.provider := by
  intro h
  have atEmpty := (Signature.certifiesReceipt_iff slow_accepted law).mp h (Buffer.empty,(0 : Word),()) 7
  change Refund Buffer.empty (slowRun Buffer.empty 0 7).1.1 (slowRun Buffer.empty 0 7).2.steps at atEmpty
  rw [show slowRun Buffer.empty 0 7 = _ from congrFun (congrFun slow_no Buffer.empty) 7] at atEmpty
  have le : (14 : Int) + Buffer.empty.stock.phi ≤ (Buffer.empty.stock.phi : Int) + 3 := atEmpty rfl
  omega

theorem offer_steps :
    (fun size n => (fast.api.bill.allowance.quote size n).steps) =
      fun _ _ => Demand.ofGate 16 0 := by kernel_rfl

theorem paid (b : Buffer) (w : Word) (s : Nat) :
    Funded b.stock.phi (phi (fastRun b w s).1.1) (fastRun b w s).2.steps (.ofGate 16 0) := by
  let f := fast.api.bind fast.provider fast.accepted
  let size := (layout fast.api.params).measure.size (b,w,())
  let n := size + fast.api.bill.growAt size
  have h := (f.priced.paid (b,w,()) s n (Nat.le_refl n)).2.1
  rw [← show (fast.api.bill.allowance.quote size n).steps = _ from congrFun (congrFun offer_steps size) n]
  exact h

/-- This theorem accepts any continuation with the stated per-exit bound.
It does not claim to have derived that bound for a particular caller. -/
theorem pay_fallback (b : Buffer) (w : Word) (s final : Nat) (next : Demand)
    (ok : Funded (phi (fastRun b w s).1.1) final next
      (.ofGate (if (fastRun b w s).1.1.isRight then 13 else 0) 0)) :
    Funded b.stock.phi final ((fastRun b w s).2.steps.seq next) (.ofGate 16 0) := by
  have main := paid b w s
  split at ok
  · rename_i h
    have rule : Refund b (fastRun b w s).1.1 (fastRun b w s).2.steps :=
      fast.satisfiesReceipt certified (b,w,()) s
    exact withinGrant main (rule h) ok (by decide)
  · exact withinGrant (debit := 16) main main.2 ok (by decide)

#print axioms pay_fallback
#print axioms slower
end Lorenz.Settlement
