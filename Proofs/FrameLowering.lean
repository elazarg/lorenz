import Proofs.FrameDelivery
import Proofs.FrameTargetBytes

/-!
# A fresh owning procedure executed by a certified stream

The three scalar inputs are grants to the procedure, including staging.
The four outer grants pay for the implementation and result transport.
The payload records an attempted transfer even when the host refuses it.
-/
namespace Lorenz.Library.FrameLowering
open Scalar Plugin FrameTarget

variable (xs : List Word) (fuel space depth steps cells frames calls : Word)
    (mem : Memory.Words) (host : List Word → Bool)

def recover (payload : Option Outcome) : Option FrameReceipt.Receipt :=
  (payload.bind Outcome.sent).bind (FrameReceipt.decode xs)

private theorem finish :
    let b := allowance steps cells frames
    recover xs (some ((decision xs fuel space depth b).finish calls.toNat host)) =
      if Funded xs.length b ∧ 0 < calls.toNat then
        Owner.invoke OwnedFrame.program xs () (allowance fuel space depth)
      else none := by
  simp only [recover, decision]
  by_cases paid : Funded xs.length (allowance steps cells frames)
  · rw [ite_eq_left paid, ← FrameReceipt.correct xs _ paid.1]
    by_cases credit : 0 < calls.toNat
    · rw [ite_eq_left (And.intro paid credit)]
      simp only [allowance]
      cases request xs fuel.toNat space.toNat depth.toNat <;> simp [Publication.finish,credit]
    · rw [ite_eq_right (fun h => credit h.2)]
      cases request xs fuel.toNat space.toNat depth.toNat <;> simp [Publication.finish,credit]
  · simp [paid,Publication.finish]

variable (len : xs.length < 2^32)
    (loaded : Funded xs.length (allowance steps cells frames) → Memory.Contains mem 0 xs)
include len loaded

/-- Interpret the bytes on arbitrary initial scratch and with the stricter
access watch. With funded transport and a credit, both executions give
the result of the staged procedure, including any charge refund. -/
theorem correct :
    let b := allowance steps cells frames
    let expected := if Funded xs.length b ∧ 0 < calls.toNat then
      Owner.invoke OwnedFrame.program xs () (allowance fuel space depth) else none
    let go := fun a => recover xs (deployed.invoke mem [word xs.length] steps cells frames calls
      [fuel,space,depth] host a)
    go {} = expected ∧ go (access xs fuel space depth b) = expected := by
  obtain ⟨plain,watch⟩ := ordinary xs fuel space depth steps cells frames calls mem host len loaded
  simp only [plain,watch,finish,and_self]

/-- With funded transport, status one means that the source grant
failed. A procedure refusal is a paid tagged result. -/
theorem denied (outer : Funded xs.length (allowance steps cells frames)) :
    deployed.invoke mem [word xs.length] steps cells frames calls
      [fuel,space,depth] host {} = some ⟨1,none⟩ ↔
      Owner.invoke OwnedFrame.program xs () (allowance fuel space depth) = none := by
  simp only [(ordinary xs fuel space depth steps cells frames calls mem host len loaded).1]
  rw [decision,ite_eq_left outer]
  have observed := FrameReceipt.present xs (allowance fuel space depth)
  rw [← Option.isNone_iff_eq_none, ← Option.isSome_eq_false_iff, ← observed]
  simp only [allowance]
  cases h : request xs fuel.toNat space.toNat depth.toNat
  · simp [Publication.finish]
  · simp only [Option.map, Option.getD, Publication.finish]
    split <;> simp

end Lorenz.Library.FrameLowering
