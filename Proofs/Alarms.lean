import Proofs.AlarmsSource
import Lorenz.Plugin.Pipeline.Usage

/-!
# Alarms within a caller-supplied packet size

The gate reserves the capped packet size before reading a sample.
The source proof identifies the actual prefix touched by the guest,
including on a failed validity check. A host refusal spends one call.
-/
namespace Lorenz.Library.Alarms
open Plugin Scalar

abbrev Funded (n : Nat) (slots : Word) (b : Budget) : Prop :=
  n ≤ 16128 ∧ 29*n + 3874 ≤ b.steps ∧ n + limit slots ≤ b.cells ∧ 1 ≤ b.frames

theorem price (n : Nat) (floor slots : Word) :
    pipeline.quote [n] [floor,slots] = ⟨29*n + 3874,n + min slots.toNat 256,1⟩ := by
  obtain ⟨shape,index,_⟩ := signature
  have bound := uniform n
  simp [Entry.quote] at bound
  rw [shape]
  simp [Pipeline.quote,Pipeline.amounts,Pipeline.stages,Pipeline.Scratch.single,Entry.handoffWidth,
    index,bound.2,Nat.min_comm]
  omega

theorem admitted (n : Nat) (floor slots : Word) (b : Budget) :
    pipeline.admitted [n] [floor,slots] b = true ↔ Funded n slots b := by
  obtain ⟨_,_,bound,cs,_⟩ := signature
  have fits : Caps.allows [16128] [n] = (decide (n ≤ 16128) && true) := rfl
  rw [Pipeline.admitted_iff,bound,cs,price]
  simp [Within,span,fits,Funded,limit]

def decision (xs : List Word) (floor slots : Word) (b : Budget) : Publication :=
  if Funded xs.length slots b then
    if 2 ≤ limit slots then .offer (packet xs floor slots) else .invalid
  else .denied

theorem outcome (xs : List Word) (floor slots : Word) (b : Budget) (calls : Nat)
    (host : List Word → Bool) :
    pipeline.run [xs] [floor,slots] b calls host = (decision xs floor slots b).finish calls host := by
  by_cases paid : Funded xs.length slots b
  · have small := Nat.lt_of_le_of_lt paid.1 (by decide : 16128 < 2^32)
    by_cases valid : 2 ≤ limit slots <;>
      simp [Pipeline.run,Pipeline.publication,sizes,admitted,offer xs floor slots small,
        decision,valid]
  · simp [Pipeline.run,Pipeline.publication,sizes,admitted,decision,paid]

/-- The emitted positions and the overflow count denote their exact
natural values. An equal reading qualifies, including at word zero. -/
theorem packet_nat (xs : List Word) (floor slots : Word) (small : xs.length < 2^32) :
    (packet xs floor slots).map BitVec.toNat =
      if hits xs floor + 1 ≤ limit slots then
        0 :: xs.zipIdx.filterMap (fun (x,i) => if floor ≤ x then some i else none)
      else [1,hits xs floor] := by
  have indices (ys : List Word) (base : Nat) (fit : ys.length + base < 2^32) :
      (positions ys floor base).map BitVec.toNat =
        (ys.zipIdx base).filterMap (fun (x,i) => if floor ≤ x then some i else none) := by
    induction ys generalizing base with
    | nil => rfl
    | cons y ys ih =>
      have rest := ih (base+1) (by simp only [List.length_cons] at fit; omega)
      by_cases high : floor ≤ y <;>
        simp [positions,high,Nat.mod_eq_of_lt (show base < 2^32 by omega)] at rest ⊢ <;> exact rest
  unfold packet
  split
  · simp [indices xs 0 (by simpa)]
  · simp [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (hits_le xs floor) small)]

/-- Exactly the words written before settlement, including a possible
one-word prefix when the slot count is too small for a valid packet. -/
def used (xs : List Word) (floor slots : Word) :=
  min (limit slots) (packet xs floor slots).length

theorem usage (xs : List Word) (floor slots : Word) (b : Budget) (calls : Nat)
    (paid : Funded xs.length slots b) :
    let u := pipeline.usage [xs] [floor,slots] b calls
    let held := xs.length + used xs floor slots
    u.steps.peak ≤ 29*xs.length + 3874 ∧ u.cells = .ofGate held held ∧ u.frames = .ofGate 1 1 := by
  have active := (admitted xs.length floor slots b).mpr paid
  have charge := pipeline.usage_bounded [xs] [floor,slots] b calls
  have high := peak xs floor slots (Nat.lt_of_le_of_lt paid.1 (by decide))
  simp only [sizes,List.map_cons,List.map_nil,price] at charge
  refine ⟨charge.1.1.1,?_,pipeline.frames_eq [xs] [floor,slots] b calls active⟩
  rw [pipeline.cells_eq [xs] [floor,slots] b calls active, signature.1]
  simp [Pipeline.passes,Pipeline.Scratch.single,sizes,high,used]

def access (xs : List Word) (floor slots : Word) : Pipeline.Watch :=
  [Memory.regions deployed.plan.first [xs.length] (used xs floor slots)]

theorem watched (xs : List Word) (floor slots : Word) (small : xs.length < 2^32) :
    pipeline.watch deployed.plan [xs] [floor,slots] = access xs floor slots := by
  rw [Pipeline.watch,signature.1,Pipeline.regions,peak xs floor slots small]
  simp only [List.map_cons,List.map_nil,Pipeline.Region.access,access,used,sizes,Pipeline.Image.first]

section
variable (xs : List Word) (floor slots steps cells frames calls : Word)
    (mem : Memory.Words) (host : List Word → Bool)
    (len : xs.length < 2^32)
    (loaded : Funded xs.length slots (allowance steps cells frames) → Memory.Contains mem 0 xs)
include len loaded

/-- Replay the pinned one-page module, with or without bounds on every
access. Only a funded call needs initialized input memory. -/
theorem execute :
    let fee := deployed.plan.tally [xs] [floor,slots] steps cells frames calls
    let result := (decision xs floor slots (allowance steps cells frames)).finish calls.toNat host
    let go := fun w => Pipeline.invokeMeter deployed.plan bytes mem [BitVec.ofNat 32 xs.length]
      steps cells frames calls [floor,slots] host w
    let priced := deployed.certificate.boundAt [xs.length] [floor,slots]
    let full := deployed.certificate.boundAt [xs.length]
    go [] = (some result,fee) ∧ go (access xs floor slots) = (some result,fee) ∧
      fee.Le priced ∧ priced.Le cap.toCost ∧ fee.Le full ∧ full.Le cap.toCost := by
  obtain ⟨_,_,_,_,count,arity,_⟩ := signature
  obtain ⟨plain,guarded,bounds⟩ :=
    deployed.execute_single xs [floor,slots] steps cells frames calls mem host len count arity
      (admitted ..) (outcome ..) (watched xs floor slots len) loaded
  have short := deployed.certificate.tally_le [xs] [floor,slots] steps cells frames calls
    (by simpa [sizes,span]) count.symm arity.symm [floor,slots] (Or.inr rfl)
  refine ⟨plain,guarded,short,?_,bounds⟩
  rw [← congrArg Wasm.Bill.toCost deployed.price]
  exact deployed.certificate.boundAt_le_bill [xs.length] [floor,slots]

/-- The packet crosses the host boundary exactly when admission,
validity and quota all succeed. The reply has no bearing on that fact. -/
theorem offered (ys : List Word) :
    let r := deployed.invoke mem [BitVec.ofNat 32 xs.length]
      steps cells frames calls [floor,slots] host
    r.bind Outcome.sent = some ys ↔
      Funded xs.length slots (allowance steps cells frames) ∧ 2 ≤ limit slots ∧ 0 < calls.toNat ∧
      ((hits xs floor + 1 ≤ limit slots ∧ ys = 0 :: positions xs floor) ∨
       (limit slots ≤ hits xs floor ∧ ys = [1,BitVec.ofNat 32 (hits xs floor)])) := by
  obtain ⟨plain,_⟩ := execute xs floor slots steps cells frames calls mem host len loaded
  simp only [Pipeline.Replay.invoke,plain,Option.bind_some,← outcome,Pipeline.sent_iff,sizes,
    List.map_cons,List.map_nil,admitted,offer xs floor slots len]
  by_cases ok : 2 ≤ limit slots
  · by_cases fits : hits xs floor + 1 ≤ limit slots
    · simp [ok,packet,fits,show ¬limit slots ≤ hits xs floor by omega,and_comm,eq_comm]
    · simp [ok,packet,fits,show limit slots ≤ hits xs floor by omega,and_comm,eq_comm]
  · simp [ok]

/-- The other three statuses never offer data. Denial takes precedence
over the validity check, and validity takes precedence over quota. -/
theorem withheld
    (stop : ¬ (Funded xs.length slots (allowance steps cells frames) ∧
      2 ≤ limit slots ∧ 0 < calls.toNat)) :
    let status := if Funded xs.length slots (allowance steps cells frames) then
      if 2 ≤ limit slots then 2 else 1 else 0
    deployed.invoke mem [BitVec.ofNat 32 xs.length] steps cells frames calls [floor,slots] host =
      some ⟨status,none⟩ := by
  obtain ⟨plain,_⟩ := execute xs floor slots steps cells frames calls mem host len loaded
  simp only [Pipeline.Replay.invoke,plain,decision]
  split
  · rename_i paid
    split
    · rename_i valid
      have empty : ¬ 0 < calls.toNat := fun credit => stop ⟨paid,valid,credit⟩
      rw [Publication.finish,ite_eq_right empty]
    · rfl
  · rfl

theorem settlement (paid : Funded xs.length slots (allowance steps cells frames))
    (valid : 2 ≤ limit slots) (credit : 0 < calls.toNat) :
    let ys := packet xs floor slots
    let r := deployed.invoke mem [BitVec.ofNat 32 xs.length]
      steps cells frames calls [floor,slots] host
    r = some ⟨if host ys then 4 else 3, some ys⟩ ∧
      r.map Outcome.spent = some 1 ∧ r.map (·.remaining calls.toNat) = some (calls.toNat - 1) := by
  obtain ⟨plain,_⟩ := execute xs floor slots steps cells frames calls mem host len loaded
  have active : decision xs floor slots (allowance steps cells frames) =
      .offer (packet xs floor slots) := by rw [decision,ite_eq_left paid,ite_eq_left valid]
  simp [Pipeline.Replay.invoke,plain,active,credit,Publication.finish,Outcome.spent,Outcome.remaining]

end

end Lorenz.Library.Alarms
