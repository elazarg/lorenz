import Proofs.ReturnBytes
import Lorenz.Plugin.Pipeline.Usage

/-!
# Return one framed settlement or make no attempt

The two imported providers can vary independently. The source law
covers every combination. The metered replay checks the original pair.
-/
namespace Lorenz.Library.ReturnPayout
open Plugin Scalar Lorenz.Stream
open Payout

abbrev Funded (n p : Nat) (b : Budget) : Prop :=
  n ≤ 512 ∧ p ≤ 512 ∧ 21*n*n + 10*n*p + 55*n + 53 ≤ b.steps ∧
    4*n+p+2 ≤ b.cells ∧ 1 ≤ b.frames

private theorem ports (fast once : Bool) :
    let c := FramedPayout.chain fast once
    c.first.provider.readers.length = 1 ∧ c.first.provider.params.length = 0 ∧
      c.last.provider.readers.length = 2 ∧ c.last.provider.params.length = 1 ∧
      ∀ n, c.first.provider.widthAt [n] = n := by
  obtain ⟨_,cut,params,last,_,room,_,out,_⟩ := FramedPayout.signature fast once
  have pay := Payout.verified once
  refine ⟨cut,params,?_,?_,?_⟩
  · rw [last,pay.count]
  · rw [last,pay.arity]
  · intro n
    simp [Func.widthAt,room,out,amount,Loan.Bound.eval]

theorem price (fast once : Bool) (n p : Nat) (args : List Word) :
    (program fast once).quote [n,p] args =
      ⟨21*n*n + 10*n*p + 55*n + 53, 4*n+p+2, 1⟩ := by
  obtain ⟨cut,_,readers,_,width⟩ := ports fast once
  have bill : (FramedPayout.chain fast once).quote [n,p] =
      ⟨21*n*n + 10*n*p + 45*n + 40,n+p+n+n,1⟩ :=
    (FramedPayout.verified fast once).quote n p
  simp [Chain.quote,Chain.cut,cut,width] at bill
  have middle : (FramedPayout.chain fast once).last.provider.widthAt [n,p] = n := by omega
  rw [shape]
  simp [Pipeline.quote,Pipeline.amounts,Pipeline.stages,cut,width,readers,middle,
    Entry.transferSteps,(FramedPayout.chain fast once).direct.1,(FramedPayout.chain fast once).direct.2,
    Entry.handoffWidth,(FramedPayout.chain fast once).plain,
    (FramedPayout.chain fast once).terminal,uncapped,
    Pipeline.Scratch.single,Pipeline.Scratch.prepend,
    (rates n).1,(rates n).2]
  constructor <;> omega

private theorem flat (fast once : Bool) : (program fast once).caps = [] := by
  rw [shape]
  simp only [Pipeline.caps, encoder, List.drop_nil, List.append_nil]
  exact (FramedPayout.verified fast once).uniform

theorem admitted (fast once : Bool) (n p : Nat) (args : List Word) (b : Budget) :
    (program fast once).admitted [n,p] args b = true ↔ Funded n p b := by
  have size : (program fast once).limit = 512 := by
    rw [shape]
    exact (FramedPayout.signature fast once).1
  rw [Pipeline.admitted_iff,size,price]
  simp [Within,flat,Funded,span,Nat.max_le,and_assoc]

theorem offer (fast once : Bool) (wire policy : List Word) (control : Word)
    (small : wire.length ≤ 512) :
    (program fast once).offer [wire,policy] [control] =
      (FramedPayout.result wire policy control).map Frames.frame := by
  obtain ⟨cut,params,readers,args,_⟩ := ports fast once
  have run : (FramedPayout.chain fast once).offer [wire,policy] [control] =
      FramedPayout.result wire policy control :=
    (FramedPayout.verified fast once).offer wire policy control small
  rw [← run,shape]
  simp only [Pipeline.offer,Chain.offer,Chain.cut,Chain.splitAt,cut,params,readers,args,
    List.take_succ_cons,List.take_zero,List.drop_succ_cons,List.drop_zero,frame,
    Option.map_eq_bind,Option.bind_assoc,Function.comp_def]

def decision (wire policy : List Word) (control : Word) (b : Budget) : Publication :=
  if Funded wire.length policy.length b then
    let report := FramedPayout.result wire policy control
    (report.map (Publication.offer ∘ Frames.frame)).getD .invalid
  else .denied

/-- All four source combinations agree for every budget, credit and host. -/
theorem outcome (fast once : Bool) (wire policy : List Word) (control : Word) (b : Budget)
    (calls : Nat) (host : List Word → Bool) :
    (program fast once).run [wire,policy] [control] b calls host =
      (decision wire policy control b).finish calls host := by
  simp only [Pipeline.run,Pipeline.publication,sizes,List.map_cons,List.map_nil,admitted,decision]
  split
  · rename_i paid
    rw [offer _ _ _ _ _ paid.1,Option.map_map]
  · rfl

theorem sent_iff (wire policy : List Word) (control : Word) (b : Budget)
    (calls : Nat) (host : List Word → Bool) (out : List Word) :
    ((decision wire policy control b).finish calls host).sent = some out ↔
      Funded wire.length policy.length b ∧ 0 < calls ∧ ∃ batch, wire = Frames.frame batch ∧
        Natural.Valid batch policy control ∧
        out = Frames.frame (Natural.encode (Natural.grouped batch)) := by
  rw [← outcome false false,Pipeline.sent_iff]
  simp only [sizes,List.map_cons,List.map_nil,admitted]
  apply and_congr_right
  intro paid
  rw [offer _ _ _ _ _ paid.1,Option.map_eq_some_iff,and_comm]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨report,ok,rfl⟩
    obtain ⟨batch,wireEq,valid,rfl⟩ := (FramedPayout.result_iff ..).mp ok
    exact ⟨batch,wireEq,valid,rfl⟩
  · rintro ⟨batch,wireEq,valid,rfl⟩
    exact ⟨_,(FramedPayout.result_iff ..).mpr ⟨batch,wireEq,valid,rfl⟩,rfl⟩

/-- A receiver can decode the entire attempt, even a refused one, to
obtain complete rows with exact amounts and the original control total. -/
theorem sent_settlement {wire policy : List Word} {control : Word} {b : Budget}
    {calls : Nat} {host : List Word → Bool} {out : List Word}
    (sent : ((decision wire policy control b).finish calls host).sent = some out) :
    ∃ batch report, wire = Frames.frame batch ∧ Frames.decode out = (report,1) ∧
      Natural.Settlement batch policy control report := by
  obtain ⟨paid,_,batch,rfl,valid,rfl⟩ := (sent_iff ..).mp sent
  have small : batch.length < 2^32 := by
    have := FramedPayout.frame_length batch
    have := paid.1
    omega
  exact ⟨batch,_,rfl,Frames.decode_frame _,Natural.settlement (fast := false) small
    ((Natural.payout_iff _ _ _ _ _ small).mpr ⟨valid,rfl⟩)⟩

theorem conservation (wire policy : List Word) (control : Word) (b : Budget)
    (calls : Nat) (host : List Word → Bool) :
    let r := (decision wire policy control b).finish calls host
    r.spent ≤ 1 ∧ r.remaining calls + r.spent = calls := by
  refine ⟨by unfold Outcome.spent; split <;> decide,?_⟩
  rw [← outcome false false]
  exact (Pipeline.conservation ..).2

/-- Failed decoding or validation omits the encoder entirely, including
its dispatch, work and scratch reservation in the realized pass usage. -/
theorem early_exit (fast once : Bool) (wire policy : List Word) (control : Word)
    (b : Budget) (calls : Nat) (host : List Word → Bool)
    (paid : Funded wire.length policy.length b)
    (bad : FramedPayout.result wire policy control = none) :
    let c := FramedPayout.chain fast once
    (decision wire policy control b).finish calls host = ⟨1,none⟩ ∧
      (program fast once).passes [wire,policy] [control] =
        (Pipeline.more c.first (.last c.last)).passes [wire,policy] [control] := by
  obtain ⟨cut,params,readers,args,_⟩ := ports fast once
  have failed : (FramedPayout.chain fast once).offer [wire,policy] [control] = none :=
    ((FramedPayout.verified fast once).offer wire policy control paid.1).trans bad
  refine ⟨by rw [decision,ite_eq_left paid,bad]; rfl,?_⟩
  rw [shape]
  simp only [Pipeline.passes,Chain.offer,Chain.cut,Chain.splitAt,cut,params,readers,args,
    List.take_succ_cons,List.take_zero,List.drop_succ_cons,List.drop_zero,
    Entry.offer,Func.run] at failed ⊢
  split
  · rfl
  · rename_i valid
    split
    · rename_i invalid
      simp [invalid]
    · rename_i valid'
      simp at failed
      exact (valid' (failed valid)).elim

/-- Permission to read a buffer ends at its predecessor's actual output
length. A failed pass grants no access to a successor. -/
def access (wire policy : List Word) (control : Word) : Pipeline.Watch :=
  let d := Frames.decode wire
  let p := (FramedPayout.chain false false).last.provider.run [d.1,policy] [control]
  Memory.regions deployed.plan.first [wire.length] d.1.length ::
    if d.2 = 0 then [] else
      Memory.regions middle.plan [d.1.length,policy.length] p.1.length ::
        if p.2 = 0 then [] else
          [Memory.regions deployed.plan.last [p.1.length] (Frames.frame p.1).length]

theorem watched (wire policy : List Word) (control : Word) :
    pipeline.watch deployed.plan [wire,policy] [control] = access wire policy control := by
  obtain ⟨src,_,_,_,dec,pay⟩ := signature
  obtain ⟨cut,params,readers,args,_⟩ := ports false false
  obtain ⟨_,_,_,_,_,_,_,_,_,run⟩ := FramedPayout.signature false false
  have enc (xs : List Word) :
      (encoder.provider.pass [xs] []).1.sink.high = (Frames.frame xs).length :=
    by rw [show encoder.provider = Frames.encoder.provider.accept (.lit 1) from rfl,
      Func.peak_accept,Frames.encoder_peak]
  rw [Pipeline.watch,src,shape,route]
  simp only [Pipeline.regions,Pipeline.Region.access,cut,params,readers,args,
    apply_ite (List.map Pipeline.Region.access),List.take_succ_cons,List.take_zero,
    List.drop_succ_cons,List.drop_zero,sizes,List.map_cons,List.map_nil,
    (FramedPayout.chain false false).first.provider.peak_eq _ _ dec,
    (FramedPayout.chain false false).last.provider.peak_eq _ _ pay,run,enc]
  simp only [access,Frames.decode,Pipeline.Image.first,Pipeline.Image.last,Pipeline.Route.start,
    Bool.false_eq_true,↓reduceIte]
  rfl

/-- Ordinary execution and replay restricted to the per-pass access masks
agree on the result and fee. Denial requires no initialized memory. -/
theorem execute (wire policy : List Word) (control steps cells frames calls : Word)
    (mem : Memory.Words) (host : List Word → Bool)
    (n : wire.length < 2^32) (p : policy.length < 2^32)
    (loaded : Funded wire.length policy.length (allowance steps cells frames) →
      Memory.Contains mem 0 wire ∧ Memory.Contains mem 512 policy) :
    deployed.Executes wire policy [control] steps cells frames calls mem host
      ((decision wire policy control (allowance steps cells frames)).finish calls.toNat host) := by
  obtain ⟨src,count,arity,limit,_⟩ := signature
  have gate := admitted false false wire.length policy.length [control] (allowance steps cells frames)
  have ran := outcome false false wire policy control (allowance steps cells frames) calls.toNat host
  have uniform := flat false false
  rw [← src] at gate ran uniform
  exact deployed.execute_pair (stride := 512)
    (funded := Funded wire.length policy.length (allowance steps cells frames))
    wire policy [control] steps cells frames calls mem host n p count arity limit uniform gate ran loaded

/-- Exact attempted payload and reply-dependent status in the submitted
module. A refusal still sends the same words and spends one credit. -/
theorem invoke_iff (wire policy : List Word) (control steps cells frames calls : Word)
    (mem : Memory.Words) (host : List Word → Bool)
    (n : wire.length < 2^32) (p : policy.length < 2^32)
    (loaded : Funded wire.length policy.length (allowance steps cells frames) →
      Memory.Contains mem 0 wire ∧ Memory.Contains mem 512 policy) (out : List Word) :
    deployed.invoke mem [BitVec.ofNat 32 wire.length,BitVec.ofNat 32 policy.length]
      steps cells frames calls [control] host = some ⟨if host out then 4 else 3,some out⟩ ↔
      Funded wire.length policy.length (allowance steps cells frames) ∧ 0 < calls.toNat ∧
        ∃ batch, wire = Frames.frame batch ∧ Natural.Valid batch policy control ∧
          out = Frames.frame (Natural.encode (Natural.grouped batch)) := by
  rw [(execute wire policy control steps cells frames calls mem host n p loaded).plain,
    Option.some.injEq,← sent_iff _ _ _ _ _ host]
  generalize decision _ _ _ _ = pub
  cases pub <;> by_cases credit : 0 < calls.toNat <;> simp [Publication.finish,credit]
  rintro rfl
  rfl

end Lorenz.Library.ReturnPayout
