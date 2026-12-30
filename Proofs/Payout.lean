import Proofs.PayoutBytes
import Proofs.PayoutNatural
import Lorenz.Plugin.Publication

/-!
# Payout from staged words to one metered call

The same client and independent mathematical specification apply to
both binaries. Only the first matching cap counts. An attempted payload
conserves the total even on host refusal. Scratch can differ on rejection.
-/
namespace Lorenz.Library.Payout
open Plugin Scalar

abbrev Funded (n p : Nat) (b : Budget) : Prop :=
  n ≤ 512 ∧ p ≤ 512 ∧ 21*n*n + 10*n*p + 37*n + 31 ≤ b.steps ∧
    n+p+n ≤ b.cells ∧ 1 ≤ b.frames

def decision (batch policy : List Word) (control : Word) (b : Budget) : Publication :=
  if Funded batch.length policy.length b then
    if Natural.Valid batch policy control then .offer (Natural.encode (Natural.grouped batch))
    else .invalid
  else .denied

/-- These are the exact conditions for a call. The host can refuse it,
and in that case the attempt still costs one credit. -/
theorem sent_iff (batch policy : List Word) (control : Word) (b : Budget)
    (calls : Nat) (host : List Word → Bool) (out : List Word) :
    ((decision batch policy control b).finish calls host).sent = some out ↔
      Funded batch.length policy.length b ∧ Natural.Valid batch policy control ∧
        0 < calls ∧ out = Natural.encode (Natural.grouped batch) := by
  by_cases funded : Funded batch.length policy.length b
  · rw [decision, ite_eq_left funded, and_iff_right funded]
    by_cases valid : Natural.Valid batch policy control
    · by_cases credit : 0 < calls <;> simp [valid, credit, Publication.finish]
      exact eq_comm
    · simp [valid, Publication.finish]
  · simp [decision, funded, Publication.finish]

theorem sent_settlement {batch policy : List Word} {control : Word} {b : Budget}
    {calls : Nat} {host : List Word → Bool} {out : List Word}
    (sent : ((decision batch policy control b).finish calls host).sent = some out) :
    Natural.Settlement batch policy control out := by
  obtain ⟨funded,valid,_,eq⟩ := (sent_iff ..).mp sent
  have small := Nat.lt_of_le_of_lt funded.1 (show 512 < 2^32 by decide)
  exact Natural.settlement (fast := false) small
    ((Natural.payout_iff _ _ _ _ _ small).mpr ⟨valid,eq⟩)

structure Verified {src code bound} (r : Replay src code bound) : Prop where
  count : r.entry.provider.readers.length = 2
  arity : r.entry.provider.params.length = 1
  limit : r.entry.limit = 512
  uniform : r.entry.caps = []
  quote : ∀ n p, r.entry.quote [n,p] = ⟨21*n*n + 10*n*p + 37*n + 31, n+p+n, 1⟩
  offer : ∀ batch policy control, batch.length < 2^32 →
    r.entry.offer [batch,policy] [control] = Natural.expected batch policy control

theorem verified (fast : Bool) : Verified (deployed fast) := by
  obtain ⟨size,rd,ps,body,_⟩ := signature fast
  refine ⟨congrArg List.length rd,congrArg List.length ps,size,?_,price fast,?_⟩
  · cases fast <;> kernel_rfl
  intro batch policy control small
  exact (run fast _ rd ps body batch policy control).trans
    (Natural.payout_eq_expected fast batch policy control small)

namespace Verified
variable {src code bound} {r : Replay src code bound} (d : Verified r)
include d

theorem admitted (n p : Nat) (b : Budget) :
    r.entry.admitted [n,p] b = true ↔ Funded n p b := by
  rw [Entry.admitted, d.limit, d.uniform, d.quote]
  simp [Within, Funded, span, Nat.max_le, and_assoc]

theorem publication (batch policy : List Word) (control : Word) (b : Budget) :
    r.entry.publication [batch,policy] [control] b = decision batch policy control b := by
  simp only [Entry.publication, sizes, List.map_cons, List.map_nil, d.admitted, decision]
  split
  · rename_i yes
    rw [d.offer _ _ _ (Nat.lt_of_le_of_lt yes.1 (by decide)), Natural.expected]
    split <;> rfl
  · rfl

theorem outcome (batch policy : List Word) (control : Word) (b : Budget)
    (calls : Nat) (host : List Word → Bool) :
    r.entry.run [batch,policy] [control] b calls host =
      (decision batch policy control b).finish calls host := by
  rw [Entry.run_publication, d.publication]

/-- See `verified fast` for the two submitted binaries. After admission
only the staged input prefixes and scratch up to this provider's high
water mark are needed. Denial requires no staging. -/
theorem execute (batch policy : List Word) (control steps cells frames calls : Word)
    (mem : Memory.Words) (host : List Word → Bool)
    (n : batch.length < 2^32) (p : policy.length < 2^32)
    (loaded : Funded batch.length policy.length (allowance steps cells frames) →
      Memory.Contains mem 0 batch ∧ Memory.Contains mem 512 policy) :
    let b := allowance steps cells frames
    let used := (r.entry.provider.pass [batch,policy] [control]).1.sink.high
    let bill := r.bill [batch,policy] [control] steps cells frames calls
    let expected := (some ((decision batch policy control b).finish calls.toNat host),bill.toCost)
    let go := fun a => Memory.invokeMeter r.plan code mem
      [BitVec.ofNat 32 batch.length,BitVec.ofNat 32 policy.length]
      steps cells frames calls [control] host a
    go {} = expected ∧ go (Memory.regions r.plan [batch.length,policy.length] used) = expected ∧
      bill.toCost.Le (r.plan.boundAt [batch.length,policy.length]) ∧ bill.Fits bound := by
  have proof := r.metered [batch,policy] [control] steps cells frames calls mem host
    (by simp [sizes,span]; omega) d.count.symm d.arity.symm (by
      intro gate
      obtain ⟨input,caps⟩ := loaded ((d.admitted _ _ _).mp gate)
      exact r.staged_pair d.count d.limit d.uniform input caps)
  rw [d.outcome] at proof
  exact proof

theorem invoke (batch policy : List Word) (control steps cells frames calls : Word)
    (mem : Memory.Words) (host : List Word → Bool)
    (n : batch.length < 2^32) (p : policy.length < 2^32)
    (loaded : Funded batch.length policy.length (allowance steps cells frames) →
      Memory.Contains mem 0 batch ∧ Memory.Contains mem 512 policy) :
    r.invoke mem [BitVec.ofNat 32 batch.length, BitVec.ofNat 32 policy.length]
        steps cells frames calls [control] host =
      some ((decision batch policy control (allowance steps cells frames)).finish calls.toNat host) := by
  have plain := (d.execute batch policy control steps cells frames calls mem host n p loaded).1
  exact (Memory.invokeMeter_invoke ..).symm.trans (congrArg Prod.fst plain)

end Verified

/-- The two guest images can have different bills and start with
different scratch. Each must see the same admitted inputs. -/
theorem swap (batch policy : List Word) (control steps cells frames calls : Word)
    (left right : Memory.Words) (host : List Word → Bool)
    (n : batch.length < 2^32) (p : policy.length < 2^32)
    (loaded : Funded batch.length policy.length (allowance steps cells frames) →
      (Memory.Contains left 0 batch ∧ Memory.Contains left 512 policy) ∧
      (Memory.Contains right 0 batch ∧ Memory.Contains right 512 policy)) :
    let lengths := [BitVec.ofNat 32 batch.length, BitVec.ofNat 32 policy.length]
    (deployed false).invoke left lengths steps cells frames calls [control] host =
      (deployed true).invoke right lengths steps cells frames calls [control] host :=
  ((verified false).invoke batch policy control steps cells frames calls left host n p
    (fun h => (loaded h).1)).trans
    ((verified true).invoke batch policy control steps cells frames calls right host n p
      (fun h => (loaded h).2)).symm

end Lorenz.Library.Payout
