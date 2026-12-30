import Proofs.FramedBytes
import Proofs.Payout

/-!
# Two private passes, one public settlement

An arbitrary wire can trigger a call exactly when the whole wire frames
a valid batch, both resources and a frame are funded, and a call credit
is available. The host's reply affects the status, never the payload.
-/
namespace Lorenz.Library.FramedPayout
open Plugin Scalar Lorenz.Stream
open Payout

abbrev Funded (n p : Nat) (b : Budget) : Prop :=
  n ≤ 512 ∧ p ≤ 512 ∧ 21*n*n + 10*n*p + 45*n + 40 ≤ b.steps ∧
    n+p+n+n ≤ b.cells ∧ 1 ≤ b.frames

def payload (wire : List Word) : Option (List Word) :=
  let r := Frames.decode wire
  if r.2 != 0 then some r.1 else none

theorem payload_iff (wire batch : List Word) :
    payload wire = some batch ↔ wire = Frames.frame batch := by
  by_cases h : ∃ xs, wire = (Frames.encode xs).1
  · obtain ⟨xs,hx⟩ := h
    rw [payload, ← Frames.decode_iff, hx, Frames.roundtrip]
    simp
  · have bad := (Frames.rejects_iff wire).mpr (not_exists.mp h)
    have hf : wire ≠ Frames.frame batch := by simpa [Frames.encode_eq] using not_exists.mp h batch
    simp [payload, bad, hf]

theorem frame_length (batch : List Word) :
    batch.length + 2 ≤ (Frames.frame batch).length := by
  simp only [Frames.frame,List.length_append,List.length_cons,List.length_nil]
  induction batch with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_cons,List.length_append,Frames.escape]
    split <;> simp only [List.length_cons,List.length_nil] <;> omega

def result (wire policy : List Word) (control : Word) : Option (List Word) :=
  (payload wire).bind fun batch => Natural.expected batch policy control

def decision (wire policy : List Word) (control : Word) (b : Budget) : Publication :=
  if Funded wire.length policy.length b then
    ((result wire policy control).map Publication.offer).getD .invalid
  else .denied

theorem result_iff (wire policy : List Word) (control : Word) (out : List Word) :
    result wire policy control = some out ↔ ∃ batch, wire = Frames.frame batch ∧
      Natural.Valid batch policy control ∧ out = Natural.encode (Natural.grouped batch) := by
  simp only [result,Option.bind_eq_some_iff,payload_iff,Natural.expected]
  apply exists_congr
  intro batch
  split <;> simp_all [eq_comm]

theorem sent_iff (wire policy : List Word) (control : Word) (b : Budget)
    (calls : Nat) (host : List Word → Bool) (out : List Word) :
    ((decision wire policy control b).finish calls host).sent = some out ↔
      Funded wire.length policy.length b ∧ 0 < calls ∧ ∃ batch, wire = Frames.frame batch ∧
        Natural.Valid batch policy control ∧ out = Natural.encode (Natural.grouped batch) := by
  rw [← result_iff]
  by_cases paid : Funded wire.length policy.length b
  · rw [decision, ite_eq_left paid, and_iff_right paid]
    by_cases credit : 0 < calls <;> cases h : result wire policy control <;>
      simp [credit, Publication.finish]
  · simp [decision, paid, Publication.finish]

theorem sent_settlement {wire policy : List Word} {control : Word} {b : Budget}
    {calls : Nat} {host : List Word → Bool} {out : List Word}
    (sent : ((decision wire policy control b).finish calls host).sent = some out) :
    ∃ batch, wire = Frames.frame batch ∧ Natural.Settlement batch policy control out := by
  obtain ⟨funded,_,batch,rfl,valid,eq⟩ := (sent_iff ..).mp sent
  have small : batch.length < 2^32 := by
    have := frame_length batch
    have := funded.1
    omega
  exact ⟨batch,rfl,Natural.settlement (fast := false) small
    ((Natural.payout_iff _ _ _ _ _ small).mpr ⟨valid,eq⟩)⟩

structure Verified {src code bound} (r : Chain.Replay src code bound) : Prop where
  count : r.client.parsed.readers = 2
  arity : r.client.parsed.params = 1
  limit : r.client.parsed.limit = 512
  quote : ∀ n p, r.client.parsed.quote [n,p] =
    ⟨21*n*n + 10*n*p + 45*n + 40, n+p+n+n, 1⟩
  offer : ∀ wire policy control, wire.length ≤ 512 →
    r.client.parsed.offer [wire,policy] [control] = result wire policy control

theorem verified (fast once : Bool) : Verified (deployed fast once) := by
  obtain ⟨size,cut,params,last,work,room,clock,out,run⟩ := signature fast once
  have pay := Payout.verified once
  refine ⟨?_,?_,size,?_,?_⟩
  · change (chain fast once).readers = 2
    rw [Chain.readers,cut,last,pay.count]
  · change (chain fast once).params = 1
    rw [Chain.params,params,last,pay.arity]
  · intro n p
    change (chain fast once).quote [n,p] = _
    have step := pay.quote n p
    have width : (chain fast once).first.provider.widthAt [n] = n := by
      simp [Func.widthAt,room,out,amount,Loan.Bound.eval]
    have cost : (chain fast once).first.provider.costAt [n] = 8*n+7 := by
      simp [Func.costAt,work,clock,amount,Loan.Bound.eval]
    simp only [Chain.quote,cut,List.take_succ_cons,List.take_zero,List.drop_succ_cons,
      List.drop_zero,width,cost,last]
    simp [Entry.quote] at step
    obtain ⟨a,b⟩ := step
    simp
    constructor <;> omega
  · intro wire policy control small
    change (chain fast once).offer [wire,policy] [control] = _
    have decode : (chain fast once).first.provider.run [wire] [] = Frames.decode wire := by
      rw [run]
      cases fast
      · rfl
      · exact Frames.fast_eq wire
    have first : (chain fast once).first.offer [wire] [] = payload wire := by
      rw [Entry.offer,decode]
      rfl
    simp only [Chain.offer,cut,params,List.take_succ_cons,List.take_zero,List.drop_succ_cons,
      List.drop_zero,first,last,result]
    cases h : payload wire with
    | none => rfl
    | some batch =>
      have len := frame_length batch
      rw [← (payload_iff _ _).mp h] at len
      exact pay.offer batch policy control (by omega)

namespace Verified
variable {src code bound} {r : Chain.Replay src code bound} (d : Verified r)
include d

theorem admitted (n p : Nat) (b : Budget) :
    r.client.parsed.admitted [n,p] b = true ↔ Funded n p b := by
  rw [Chain.admitted_iff, d.limit, d.quote]
  simp [Funded, span, Nat.max_le, and_assoc]

theorem outcome (wire policy : List Word) (control : Word) (b : Budget)
    (calls : Nat) (host : List Word → Bool) :
    r.client.parsed.run [wire,policy] [control] b calls host =
      (decision wire policy control b).finish calls host := by
  rw [Chain.run_publication]
  simp only [Chain.publication, sizes, List.map_cons, List.map_nil, d.admitted, decision]
  split
  · rename_i yes
    rw [d.offer _ _ _ yes.1]
  · rfl

/-- No initialization is required for denial. Otherwise the guest
receives only the wire and policy. Neither scratch region is an input. -/
theorem execute (wire policy : List Word) (control steps cells frames calls : Word)
    (mem : Memory.Words) (host : List Word → Bool)
    (n : wire.length < 2^32) (p : policy.length < 2^32)
    (loaded : Funded wire.length policy.length (allowance steps cells frames) →
      Memory.Contains mem 0 wire ∧ Memory.Contains mem 512 policy) :
    let b := allowance steps cells frames
    let fee := r.plan.tally [wire,policy] [control] steps cells frames calls
    let expected := (some ((decision wire policy control b).finish calls.toNat host),fee)
    let go := fun mask => Chain.invokeMeter r.plan code mem
      [BitVec.ofNat 32 wire.length,BitVec.ofNat 32 policy.length]
      steps cells frames calls [control] host mask
    let cap := r.certificate.boundAt [wire.length,policy.length]
    go {} = expected ∧ go (r.client.parsed.watch r.plan [wire,policy] [control]) = expected ∧
      fee.Le cap ∧ cap.Le bound.toCost := by
  have proof := r.metered [wire,policy] [control] steps cells frames calls mem host
    (by simp [sizes,span]; omega) d.count.symm d.arity.symm (by
      intro gate
      obtain ⟨input,caps⟩ := loaded ((d.admitted _ _ _).mp gate)
      exact Memory.staged_pair d.count d.limit rfl input caps)
  rw [d.outcome] at proof
  exact proof

theorem invoke (wire policy : List Word) (control steps cells frames calls : Word)
    (mem : Memory.Words) (host : List Word → Bool)
    (n : wire.length < 2^32) (p : policy.length < 2^32)
    (loaded : Funded wire.length policy.length (allowance steps cells frames) →
      Memory.Contains mem 0 wire ∧ Memory.Contains mem 512 policy) :
    r.invoke mem [BitVec.ofNat 32 wire.length, BitVec.ofNat 32 policy.length]
        steps cells frames calls [control] host =
      some ((decision wire policy control (allowance steps cells frames)).finish calls.toNat host) :=
  congrArg Prod.fst (d.execute wire policy control steps cells frames calls mem host n p loaded).1

end Verified

/-- The two provider choices can change independently, as can the old
scratch contents. Status and attempted words are unchanged. -/
theorem swap (a b x y : Bool) (wire policy : List Word) (control steps cells frames calls : Word)
    (left right : Memory.Words) (host : List Word → Bool)
    (n : wire.length < 2^32) (p : policy.length < 2^32)
    (loaded : Funded wire.length policy.length (allowance steps cells frames) →
      (Memory.Contains left 0 wire ∧ Memory.Contains left 512 policy) ∧
      (Memory.Contains right 0 wire ∧ Memory.Contains right 512 policy)) :
    let lengths := [BitVec.ofNat 32 wire.length, BitVec.ofNat 32 policy.length]
    (deployed a b).invoke left lengths steps cells frames calls [control] host =
      (deployed x y).invoke right lengths steps cells frames calls [control] host :=
  ((verified a b).invoke wire policy control steps cells frames calls left host n p
    (fun h => (loaded h).1)).trans
    ((verified x y).invoke wire policy control steps cells frames calls right host n p
      (fun h => (loaded h).2)).symm

end Lorenz.Library.FramedPayout
