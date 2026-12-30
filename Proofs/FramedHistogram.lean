import Proofs.FramedHistogramBytes
import Lorenz.Plugin.Pipeline.Usage

/-!
# Decode one complete frame, count its keys, then frame the counts

The same proof covers empty payloads, escaped zeroes and malformed
wires. Only the final helper can publish. The decoder and encoder use
the same addresses under different per-call memory permissions.
-/
namespace Lorenz.Library.FramedHistogram
open Plugin Scalar Lorenz.Stream

abbrev Funded (n : Nat) (b : Budget) : Prop :=
  n ≤ 4095 ∧ 31*n + 32 ≤ b.steps ∧ 4*n + 2 ≤ b.cells ∧ 1 ≤ b.frames

private theorem widths (n : Nat) :
    decoder.provider.widthAt [n] = n ∧ counter.provider.widthAt [n] = n := by
  have p := prices n
  simp [Entry.quote] at p
  omega

theorem price (n : Nat) (args : List Word) : pipeline.quote [n] args = ⟨31*n + 32, 4*n + 2, 1⟩ := by
  obtain ⟨shape,_,_,_,first,second⟩ := signature
  have p := prices n
  simp [Entry.quote] at p
  rw [shape]
  simp [Pipeline.quote, Pipeline.amounts, Pipeline.stages, first, second,
    Entry.transferSteps, show decoder.transfer = none by kernel_rfl,
    show counter.transfer = none by kernel_rfl, Entry.handoffWidth, uncapped.1, uncapped.2.1, uncapped.2.2,
    Pipeline.Scratch.single, Pipeline.Scratch.prepend,
    (widths n).1, (widths n).2]
  constructor <;> omega

private theorem flat : pipeline.caps = [] := by kernel_rfl

theorem admitted (n : Nat) (args : List Word) (b : Budget) :
    pipeline.admitted [n] args b = true ↔ Funded n b := by
  rw [Pipeline.admitted_iff, signature.2.1, price]
  simp [Within, flat, Funded, span]

private theorem decode (wire : List Word) :
    decoder.provider.run [wire] [] = Frames.decode wire := by
  rw [Func.run,providers.1]
  rfl

private theorem count (keys : List Word) :
    counter.provider.run [keys] [] = (Histogram.bins keys,1) := by
  rw [providers.2.1, Histogram.run]

private theorem encode (bins : List Word) :
    encoder.provider.run [bins] [] = (Frames.frame bins,1) := by
  have adapter : encoder.provider.run [bins] [] =
      (Frames.encoder.provider.accept (.lit 1)).run [bins] [] := by
    simp only [Func.run,providers.2.2]
  rw [adapter, Func.run_accept _ _ _ _ (by kernel_rfl)]
  have enc := Frames.encode_eq bins
  unfold Frames.encode at enc
  rw [enc]
  rfl

theorem offer (wire : List Word) :
    pipeline.offer [wire] [] = if (Frames.decode wire).2 = 0 then none
      else some (Frames.frame (Histogram.bins (Frames.decode wire).1)) := by
  obtain ⟨shape,_,_,_,first,second⟩ := signature
  rw [shape]
  by_cases h : (Frames.decode wire).2 = 0#32 <;>
    simp [Pipeline.offer,Entry.offer,first,second,decode,count,encode,h]

private theorem malformed (wire : List Word) :
    (Frames.decode wire).2 = 0 ↔ ∀ keys, wire ≠ Frames.frame keys := by
  simpa only [Frames.encode_eq] using Frames.rejects_iff wire

theorem offer_iff (wire out : List Word) :
    pipeline.offer [wire] [] = some out ↔ ∃ keys, wire = Frames.frame keys ∧
      out = Frames.frame (Histogram.bins keys) := by
  rw [offer]
  constructor
  · intro ok
    split at ok
    · cases ok
    · rename_i valid
      have framed : ∃ keys, wire = Frames.frame keys := by
        apply Classical.byContradiction
        intro none
        exact valid ((malformed wire).mpr (not_exists.mp none))
      obtain ⟨keys,rfl⟩ := framed
      rw [Frames.decode_frame] at ok
      exact ⟨keys,rfl,(Option.some.inj ok).symm⟩
  · rintro ⟨keys,rfl,rfl⟩
    simp [Frames.decode_frame]

def decision (wire : List Word) (b : Budget) : Publication :=
  if Funded wire.length b then
    let result := Frames.decode wire
    if result.2 = 0 then .invalid else .offer (Frames.frame (Histogram.bins result.1))
  else .denied

theorem outcome (wire : List Word) (b : Budget) (calls : Nat) (host : List Word → Bool) :
    pipeline.run [wire] [] b calls host = (decision wire b).finish calls host := by
  simp only [Pipeline.run,Pipeline.publication,sizes,List.map_cons,List.map_nil,
    admitted,offer,decision]
  split
  · split <;> rfl
  · rfl

theorem sent_iff (wire out : List Word) (b : Budget) (calls : Nat) (host : List Word → Bool) :
    (pipeline.run [wire] [] b calls host).sent = some out ↔
      Funded wire.length b ∧ 0 < calls ∧ ∃ keys, wire = Frames.frame keys ∧
        out = Frames.frame (Histogram.bins keys) := by
  rw [Pipeline.sent_iff,offer_iff,← admitted _ []]
  exact and_congr_right fun _ => and_comm

/-- The zero-length payload is valid and still gets a terminator. -/
theorem empty (b : Budget) (calls : Nat) (host : List Word → Bool)
    (paid : Funded 2 b) (credit : 0 < calls) :
    (pipeline.run [[0,1]] [] b calls host).sent = some [0,1] :=
  (sent_iff ..).mpr ⟨paid,credit,[],rfl,rfl⟩

/-- The decoder has permission to write only its actual output prefix.
On success each consumer can read only the retained predecessor output. -/
def access (wire : List Word) : Pipeline.Watch :=
  let result := Frames.decode wire
  let k := result.1.length
  Memory.regions deployed.plan.first [wire.length] k ::
    if result.2 = 0 then [] else
      [Memory.regions middle.plan [k] k,
       Memory.regions deployed.plan.last [k] (Frames.frame (Histogram.bins result.1)).length]

theorem watched (wire : List Word) : pipeline.watch deployed.plan [wire] [] = access wire := by
  obtain ⟨shape,_,_,_,first,second⟩ := signature
  rw [Pipeline.watch,shape,route]
  simp only [Pipeline.regions,Pipeline.Region.access,List.map_cons,List.map_nil,
    apply_ite (List.map Pipeline.Region.access),first,second,
    List.take_succ_cons,List.drop_succ_cons,
    List.take_nil,List.drop_nil,decode,count]
  simp [providers.1,providers.2.1,providers.2.2,Frames.decoder_peak,Histogram.peak,
    Func.peak_accept,Frames.encoder_peak,sizes,access,Pipeline.Image.first,Pipeline.Image.last,
    Pipeline.Route.start]

private def firstPrepared : {c : Pipeline} → Pipeline.Lowered c → Plugin.Prepared c.first
  | _, .last a => a
  | _, .more a _ => a

private def decoderPlan : Plugin.Prepared decoder := firstPrepared deployed.certificate.code

private theorem initial_call :
    let a := deployed.plan.route.start
    let d := decoderPlan
    a.plan.body = d.plan.body ∧ a.plan.result = d.plan.result ∧
    a.plan.readers = 1 ∧ decoder.provider.params.length = 0 := by
  dsimp only
  simp only [← Prod.mk.injEq]
  kernel_rfl

/-- A malformed wire returns from the wrapper immediately after decoding.
Neither the histogram nor the encoder contributes to its actual cost. -/
theorem reject_cost (wire : List Word) (steps cells frames calls : Word)
    (paid : Funded wire.length (allowance steps cells frames))
    (bad : ∀ keys, wire ≠ Frames.frame keys) :
    let s := initial [wire] [] steps cells frames calls
    let a := deployed.plan.route.start
    deployed.plan.tally [wire] [] steps cells frames calls =
      appendCost (Memory.gateMeter deployed.plan.gate s.env deployed.plan.saves).2
        (a.forward (a.plan.body.meter [wire] s).2 Memory.ret) := by
  obtain ⟨_,_,readers,words,first,_⟩ := signature
  obtain ⟨body,index,count,arity⟩ := initial_call
  have len : span (sizes [wire]) < 2^32 := by
    have limit := paid.1
    simp [span,sizes]
    omega
  have entered := deployed.certificate.gateMeter [wire] [] steps cells frames calls len
    readers.symm words.symm
  rw [show sizes [wire] = [wire.length] from rfl,(admitted _ [] _).mpr paid] at entered
  have uniform : decoder.caps = [] := by kernel_rfl
  have size : span (sizes [wire]) ≤ decoder.limit := by
    change _ ≤ pipeline.limit
    rw [signature.2.1]
    simpa [sizes,span] using paid.1
  obtain ⟨s,ran,_,status,_⟩ := decoderPlan.pass [wire] [] steps cells frames calls
    (show [wire].length = decoder.provider.readers.length from first.symm)
    (show ([] : List Word).length = decoder.provider.params.length from arity.symm)
    ⟨size,by rw [uniform]; rfl⟩
  rw [decode,(malformed wire).mpr bad] at status
  change (Memory.gateMeter deployed.plan.gate (initial [wire] [] steps cells frames calls).env
    deployed.plan.saves).1 = some true at entered
  simp only [Pipeline.Image.tally,entered,ite_true]
  conv => lhs; rw [route,Pipeline.Route.tally]
  simp only [count,List.take_succ_cons,List.take_nil,Code.meter_eval,body,ran,
    Option.getD_some,index,status,ite_true]

section
variable (wire : List Word) (steps cells frames calls : Word)
  (mem : Memory.Words) (host : List Word → Bool)
  (len : wire.length < 2^32)
  (loaded : Funded wire.length (allowance steps cells frames) → Memory.Contains mem 0 wire)
include len loaded

/-- The same checked bytes execute with ordinary memory and with each
helper restricted to its own input and output prefixes. A denial needs
no input initialization, and scratch may contain arbitrary words. -/
theorem execute :
    let fee := deployed.plan.tally [wire] [] steps cells frames calls
    let go := fun mask => Pipeline.invokeMeter deployed.plan bytes mem [BitVec.ofNat 32 wire.length]
      steps cells frames calls [] host mask
    let expected := (some ((decision wire (allowance steps cells frames)).finish calls.toNat host),fee)
    let bound := deployed.certificate.boundAt [wire.length]
    go [] = expected ∧ go (access wire) = expected ∧ fee.Le bound ∧ bound.Le cap.toCost := by
  obtain ⟨_,_,readers,args,_⟩ := signature
  exact deployed.execute_single wire [] steps cells frames calls mem host len readers args
    (admitted ..) (outcome ..) (watched wire) loaded

/-- Host refusal changes the status but leaves the offered frame intact. -/
theorem publishes (out : List Word) :
    let sent := fun mask => (deployed.invoke mem [BitVec.ofNat 32 wire.length]
      steps cells frames calls [] host mask).bind Outcome.sent
    let allowed := Funded wire.length (allowance steps cells frames) ∧ 0 < calls.toNat ∧
      ∃ keys, wire = Frames.frame keys ∧ out = Frames.frame (Histogram.bins keys)
    (sent [] = some out ↔ allowed) ∧ (sent (access wire) = some out ↔ allowed) := by
  obtain ⟨plain,guarded,_⟩ := execute wire steps cells frames calls mem host len loaded
  simp only [Pipeline.Replay.invoke,plain,guarded,Option.bind_some,← outcome,sent_iff,and_self]

/-- All counters are natural occurrence counts. The number of bins equals
the decoded key count, so larger unsigned keys cannot contribute a bin. -/
theorem counts (out : List Word)
    (sent : (deployed.invoke mem [BitVec.ofNat 32 wire.length] steps cells frames calls [] host).bind
      Outcome.sent = some out) :
    ∃ keys, wire = Frames.frame keys ∧ (Frames.decode out).2 = 1 ∧
      (Frames.decode out).1.length = keys.length ∧
      ∀ i : Nat, ((Frames.decode out).1[i]?).map BitVec.toNat =
        if i < keys.length then some ((keys.map BitVec.toNat).count i) else none := by
  obtain ⟨_,_,keys,eq,rfl⟩ :=
    (publishes wire steps cells frames calls mem host len loaded out).1.mp sent
  have small : keys.length < 2^32 := by
    have high := (decoder.pass_priced [wire] []).2
    rw [providers.1,Frames.decoder_peak] at high
    change (Frames.decode wire).1.length ≤ decoder.provider.widthAt [wire.length] at high
    rw [(widths _).1,eq,Frames.decode_frame] at high
    exact Nat.lt_of_le_of_lt high (eq ▸ len)
  rw [Frames.decode_frame]
  refine ⟨keys,eq,rfl,Histogram.bins_length keys,fun i => ?_⟩
  by_cases hi : i < keys.length
  · have inside : i < (Histogram.bins keys).length := by rwa [Histogram.bins_length]
    rw [ite_eq_left hi,List.getElem?_eq_getElem inside,Option.map_some,Histogram.bin keys small i hi]
  · simp [Histogram.bins_length,hi]

end

/-- A funded malformed input returns status 1 without any call, even when
only the decoder has memory access. Neither later helper is charged. -/
theorem rejected (wire : List Word) (steps cells frames calls : Word)
    (mem : Memory.Words) (host : List Word → Bool)
    (paid : Funded wire.length (allowance steps cells frames))
    (bad : ∀ keys, wire ≠ Frames.frame keys)
    (loaded : Memory.Contains mem 0 wire) :
    let s := initial [wire] [] steps cells frames calls
    let a := deployed.plan.route.start
    let fee := appendCost (Memory.gateMeter deployed.plan.gate s.env deployed.plan.saves).2
      (a.forward (a.plan.body.meter [wire] s).2 Memory.ret)
    let go := fun mask => Pipeline.invokeMeter deployed.plan bytes mem [BitVec.ofNat 32 wire.length]
      steps cells frames calls [] host mask
    let guarded := [Memory.regions deployed.plan.first [wire.length] (Frames.decode wire).1.length]
    go [] = (some ⟨1,none⟩,fee) ∧ go guarded = (some ⟨1,none⟩,fee) := by
  have len := Nat.lt_of_le_of_lt paid.1 (show 4095 < 2^32 by decide)
  obtain ⟨plain,restricted,_⟩ := execute wire steps cells frames calls mem host len (fun _ => loaded)
  simp only [reject_cost wire steps cells frames calls paid bad,decision,access,
    ite_eq_left paid,(malformed wire).mpr bad,ite_true,Publication.finish] at plain restricted
  exact ⟨plain,restricted⟩

end Lorenz.Library.FramedHistogram
