import Proofs.CountTopKBytes
import Proofs.TopK

/-!
# Reserving only the requested candidates

The selector keeps its old step allowance. The second pass orders at
most the requested number of samples. Its quadratic price and both
scratch widths use that same limit, before the first input read.
-/
namespace Lorenz.Library.CountTopK
open Plugin Scalar Lorenz.Stream

private theorem direct : pipeline.first.transfer = none := by kernel_rfl

def candidates (n : Nat) (p : Word) := min (min n 512) p.toNat

def stepsFor (n : Nat) (p : Word) :=
  let m := candidates n p
  240*n + m*(11*m + 16) + 2668

abbrev Funded (n : Nat) (p : Word) (b : Budget) : Prop :=
  n ≤ 4096 ∧ stepsFor n p ≤ b.steps ∧ n + 2*candidates n p ≤ b.cells ∧ 1 ≤ b.frames

theorem price (n : Nat) (p : Word) :
    pipeline.quote [n] [p] = ⟨stepsFor n p, n + 2*candidates n p, 1⟩ := by
  obtain ⟨shape,provider,index,_⟩ := signature
  have cut : TopK.chain.first.provider.readers.length = 1 := TopK.signature.2.1
  have first := (prices n).1
  have last := (prices (candidates n p)).2
  simp [Entry.quote] at first last
  have width : TopK.chain.first.provider.widthAt [n] = min n 512 := by omega
  rw [shape]
  simp [Pipeline.quote, Pipeline.amounts, Pipeline.stages, Pipeline.Scratch.two,
    Entry.transferSteps, direct, Entry.handoffWidth, provider, index, TopK.chain.terminal, cut, width, stepsFor, candidates]
  simp [candidates] at last
  constructor <;> omega

theorem length_price (n : Nat) : pipeline.quote [n] [] = TopK.chain.quote [n] := by
  obtain ⟨shape,provider,index,_⟩ := signature
  rw [shape]
  simp [Pipeline.quote,Pipeline.amounts,Pipeline.stages,Pipeline.Scratch.two,
    Entry.transferSteps,direct,Entry.handoffWidth,provider,index,Chain.quote,Chain.cut]
  omega

private theorem flat : pipeline.caps = [] := by kernel_rfl

theorem admitted (n : Nat) (p : Word) (b : Budget) :
    pipeline.admitted [n] [p] b = true ↔ Funded n p b := by
  rw [Pipeline.admitted_iff,signature.2.2.2.1,price]
  simp [Within, flat, span,Funded]

theorem covered (n : Nat) (p : Word) (b : Budget) (old : TopK.Funded n b) :
    Funded n p b := by
  have m : candidates n p ≤ min n 512 := Nat.min_le_left ..
  have work := Nat.mul_le_mul m (show 11*candidates n p + 16 ≤ 11*min n 512 + 16 by omega)
  simp only [Funded,TopK.Funded,stepsFor,TopK.stepsFor] at old ⊢
  omega

/-- The grant admits a request for eight results. Changing just the count
to nine triggers denial, as does using the original length-only gate. -/
theorem eight :
    let b : Budget := ⟨986540,4112,1⟩
    pipeline.admitted [4096] [8] b = true ∧ pipeline.admitted [4096] [9] b = false ∧
      TopK.chain.admitted [4096] b = false := by
  simp only [Bool.eq_false_iff,Ne,admitted,TopK.admitted]
  decide

theorem same_offer (xs : List Word) (p : Word) :
    pipeline.offer [xs] [p] = TopK.chain.offer [xs] [p] := by
  obtain ⟨shape,provider,_⟩ := signature
  rw [shape]
  simp only [Pipeline.offer,Entry.offer,Chain.offer,Chain.cut,Chain.splitAt,provider]

def decision (xs : List Word) (p : Word) (b : Budget) : Publication :=
  if Funded xs.length p b then
    if p.toNat ≤ 512 then .offer (TopK.top xs p.toNat) else .invalid
  else .denied

theorem outcome (xs : List Word) (p : Word) (b : Budget) (calls : Nat)
    (host : List Word → Bool) :
    pipeline.run [xs] [p] b calls host = (decision xs p b).finish calls host := by
  by_cases paid : Funded xs.length p b
  · have small : xs.length < 2^32 := Nat.lt_of_le_of_lt paid.1 (by decide)
    by_cases valid : p.toNat ≤ 512 <;>
      simp [Pipeline.run,Pipeline.publication,sizes,admitted,same_offer,
        TopK.offer xs p small,valid,decision]
  · simp [Pipeline.run,Pipeline.publication,sizes,admitted,paid,decision]

/-- Every grant accepted by the previous client gives the same status
and attempted publication, including invalid counts and host refusals. -/
theorem common (xs : List Word) (p : Word) (b : Budget) (calls : Nat)
    (host : List Word → Bool) (old : TopK.Funded xs.length b) :
    pipeline.run [xs] [p] b calls host = TopK.chain.run [xs] [p] b calls host := by
  rw [outcome,TopK.outcome,decision,TopK.decision,ite_eq_left old,ite_eq_left (covered _ p _ old)]

theorem sent_iff (xs ys : List Word) (p : Word) (b : Budget) (calls : Nat)
    (host : List Word → Bool) (len : xs.length < 2^32) :
    (pipeline.run [xs] [p] b calls host).sent = some ys ↔ Funded xs.length p b ∧
      p.toNat ≤ 512 ∧ 0 < calls ∧ ys = TopK.top xs p.toNat := by
  rw [Pipeline.sent_iff, same_offer, TopK.offer xs p len]
  by_cases valid : p.toNat ≤ 512 <;> simp [sizes,admitted,valid]
  intros
  exact and_comm.trans (and_congr_right fun _ => eq_comm)

private theorem peaks (xs : List Word) (p : Word) (len : xs.length < 2^32) :
    let middle := TopK.chain.first.provider.run [xs] [p]
    let k := TopK.used xs.length p
    (TopK.chain.first.provider.pass [xs] [p]).1.sink.high = k ∧
    middle.1.length = k ∧ (middle.2 = 0 ↔ ¬ p.toNat ≤ 512) ∧
    (TopK.chain.last.provider.pass [middle.1] []).1.sink.high = k := by
  obtain ⟨_,_,_,_,_,first,last⟩ := TopK.signature
  have size := TopK.middle_length xs p len
  have small := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_of_eq size) (TopK.used_le xs.length p).1) len
  dsimp only
  have ordered := (TopK.order_spec (TopK.chain.first.provider.run [xs] [p]).1).1.length_eq
  simp only [Func.peak_eq _ _ _ first,Func.peak_eq _ _ _ last,TopK.descending_run _ small,
    ordered,size,true_and,and_true]
  simp [TopK.first_run xs p len,flag]

/-- The selector and the ordering pass each touch just the actual
candidate count. Invalid counts skip the ordering pass entirely. -/
def access (n : Nat) (p : Word) : Pipeline.Watch :=
  let k := TopK.used n p
  Memory.regions deployed.plan.first [n] k ::
    if p.toNat ≤ 512 then [Memory.regions deployed.plan.last [k] k] else []

theorem watched (xs : List Word) (p : Word) (len : xs.length < 2^32) :
    pipeline.watch deployed.plan [xs] [p] = access xs.length p := by
  obtain ⟨shape,provider,_⟩ := signature
  obtain ⟨_,cut,words,_⟩ := TopK.signature
  unfold Chain.cut at cut
  unfold Chain.splitAt at words
  obtain ⟨first,size,flag,last⟩ := peaks xs p len
  rw [Pipeline.watch,shape,route]
  simp only [Pipeline.regions,Pipeline.Region.access,List.map_cons,List.map_nil,
    apply_ite (List.map Pipeline.Region.access),provider,cut,words,List.take_succ_cons,
    List.drop_succ_cons,List.take_zero,List.drop_zero,sizes,first,size,flag,last,access]
  by_cases valid : p.toNat ≤ 512 <;> simp [valid,Pipeline.Image.first,Pipeline.Image.last,Pipeline.Route.start]

theorem cells (xs : List Word) (p : Word) (b : Budget) (calls : Nat)
    (paid : Funded xs.length p b) :
    let held := xs.length + 2 * TopK.used xs.length p
    (pipeline.usage [xs] [p] b calls).cells = .ofGate held held := by
  obtain ⟨shape,provider,_⟩ := signature
  obtain ⟨_,cut,words,_⟩ := TopK.signature
  unfold Chain.cut at cut
  unfold Chain.splitAt at words
  obtain ⟨first,_,valid,last⟩ := peaks xs p (Nat.lt_of_le_of_lt paid.1 (by decide))
  rw [pipeline.cells_eq [xs] [p] b calls ((admitted ..).mpr paid),shape]
  simp only [Func.run] at valid last
  simp only [Pipeline.passes,provider,cut,words,sizes,List.map_cons,List.map_nil,
    List.take_succ_cons,List.drop_succ_cons,List.take_zero,List.drop_zero,first,last,valid]
  by_cases ok : p.toNat ≤ 512
  · simp [ok,Pipeline.Scratch.two,Nat.two_mul]
  · simp [ok,Pipeline.Scratch.single,TopK.used]

section
variable (xs : List Word) (p steps cells frames calls : Word)
    (mem : Memory.Words) (host : List Word → Bool)
    (len : xs.length < 2^32)
    (loaded : Funded xs.length p (allowance steps cells frames) → Memory.Contains mem 0 xs)
include len loaded

/-- Both the quote for this count and the length-only quote cover
the exact charge. A denial needs no input initialization. -/
theorem execute :
    let fee := deployed.plan.tally [xs] [p] steps cells frames calls
    let result := (decision xs p (allowance steps cells frames)).finish calls.toNat host
    let go := fun w => Pipeline.invokeMeter deployed.plan bytes mem [BitVec.ofNat 32 xs.length]
      steps cells frames calls [p] host w
    let priced := deployed.certificate.boundAt [xs.length] [p]
    let full := deployed.certificate.boundAt [xs.length]
    go [] = (some result,fee) ∧ go (access xs.length p) = (some result,fee) ∧
      fee.Le priced ∧ priced.Le cap.toCost ∧ fee.Le full ∧ full.Le cap.toCost := by
  obtain ⟨_,_,_,_,count,arity⟩ := signature
  obtain ⟨plain,guarded,uniform⟩ :=
    deployed.execute_single xs [p] steps cells frames calls mem host len count arity
      (admitted ..) (outcome ..) (watched xs p len) loaded
  have short := deployed.certificate.tally_le [xs] [p] steps cells frames calls
    (by simpa [sizes,span]) count.symm arity.symm [p] (Or.inr rfl)
  refine ⟨plain,guarded,short,?_,uniform⟩
  rw [← congrArg Wasm.Bill.toCost deployed.price]
  exact deployed.certificate.boundAt_le_bill [xs.length] [p]

/-- A zero count still offers an empty list. An oversized count never
makes a call. A host refusal still represents an attempted publication. -/
theorem offered (ys : List Word) :
    let allowed := Funded xs.length p (allowance steps cells frames) ∧
      p.toNat ≤ 512 ∧ 0 < calls.toNat ∧ ys = TopK.top xs p.toNat
    let sent := fun w => (deployed.invoke mem [BitVec.ofNat 32 xs.length]
      steps cells frames calls [p] host w).bind Outcome.sent
    (sent [] = some ys ↔ allowed) ∧ (sent (access xs.length p) = some ys ↔ allowed) := by
  obtain ⟨plain,guarded,_⟩ := execute xs p steps cells frames calls mem host len loaded
  simp only [Pipeline.Replay.invoke,plain,guarded,Option.bind_some,← outcome,
    sent_iff xs ys p _ _ host len,and_self]

/-- On every grant the checked guest agrees with the original client
exactly when their admission decisions agree. A newly funded empty
report or a refusal is still distinguishable from denial. -/
theorem agrees_iff :
    let b := allowance steps cells frames
    deployed.invoke mem [BitVec.ofNat 32 xs.length] steps cells frames calls [p] host =
      some (TopK.chain.run [xs] [p] b calls.toNat host) ↔
        (Funded xs.length p b ↔ TopK.Funded xs.length b) := by
  obtain ⟨plain,_⟩ := execute xs p steps cells frames calls mem host len loaded
  simp only [Pipeline.Replay.invoke,plain,Option.some.injEq,TopK.outcome]
  by_cases old : TopK.Funded xs.length (allowance steps cells frames)
  · have now := covered _ p _ old
    rw [decision,TopK.decision,ite_eq_left now,ite_eq_left old]
    exact iff_of_true rfl (iff_of_true now old)
  rw [decision,TopK.decision,ite_eq_right old]
  by_cases now : Funded xs.length p (allowance steps cells frames)
  · rw [ite_eq_left now]
    refine iff_of_false ?_ (fun h => old (h.mp now))
    by_cases valid : p.toNat ≤ 512 <;> by_cases credit : 0 < calls.toNat <;>
      simp [Publication.finish,valid,credit]
  · rw [ite_eq_right now]
    exact iff_of_true rfl (iff_of_false now old)

end

end Lorenz.Library.CountTopK
