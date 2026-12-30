import Proofs.Receive
import Lorenz.Plugin.DirectDispatch

/-!
# Execute both frame decoders directly from their literal module bytes

Both instruction executions agree on the entire observable result.
Their exact operation counts and peak stacks may differ. The caller
can use each published ceiling without inspecting the wire contents.
-/
namespace Lorenz.Library.Receive
open Plugin Wasm

set_option maxRecDepth 16384 in
theorem supported : DirectBody.supported original.plan.body = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem fast_supported : DirectBody.supported replacement.plan.body = true := by decide +kernel

def Executes (bytes : ByteArray) (cap : Bill) (wire : List Word)
    (steps cells frames calls : Word) (mem : Memory.Words) (host : Direct.Host)
    (bill : Bill) : Prop :=
  let params := [BitVec.ofNat 32 wire.length,steps,cells,frames,calls]
  let expected := result wire (allowance steps cells frames) calls.toNat host
  Direct.invoke cap.ops bytes "run" params mem host =
    some (DirectFinish.returned expected,bill.toCost) ∧ bill.Fits cap

theorem Decoder.execute {src bytes cap} {r : Replay src bytes cap} (d : Decoder r)
    (good : DirectBody.supported r.plan.body = true)
    (wire : List Word) (steps cells frames calls : Word)
    (mem : Memory.Words) (host : Direct.Host)
    (len : wire.length < 2^32)
    (staged : Funded wire.length (allowance steps cells frames) → Memory.Contains mem 0 wire) :
    Executes bytes cap wire steps cells frames calls mem host
      (r.bill [wire] [] steps cells frames calls) := by
  have bound := r.bounded [wire] [] steps cells frames calls d.readers.symm
  have name : r.plan.exportName = "run" := by
    simp [Plan.exportName,r.certificate.readers,d.readers]
  have both := DirectPlan.execute r.certificate good [wire] [] steps cells frames calls mem host
    (by simpa [span,sizes] using len) d.readers.symm (by rw [d.params]; rfl) (by
      intro gate i hi
      rw [r.certificate.readers,d.readers] at hi
      have : i = 0 := by omega
      subst i
      simpa [Plan.base,r.certificate.dense,Stream.readAt] using
        staged ((d.admitted wire.length _).mp gate))
  have executed := both.1 cap.ops bound.1
  rw [name,d.outcome] at executed
  exact ⟨executed,bound⟩

/-- The two instruction traces settle the same request even with unrelated
stale scratch. They use the separate cost ceilings of the two deployments. -/
theorem both (wire : List Word) (steps cells frames calls : Word)
    (left right : Memory.Words) (host : Direct.Host)
    (len : wire.length < 2^32)
    (staged : Funded wire.length (allowance steps cells frames) →
      Memory.Contains left 0 wire ∧ Memory.Contains right 0 wire) :
    Executes bytes cap wire steps cells frames calls left host
      (original.bill [wire] [] steps cells frames calls) ∧
    Executes fastBytes fastCap wire steps cells frames calls right host
      (replacement.bill [wire] [] steps cells frames calls) :=
  ⟨original_ok.execute supported wire steps cells frames calls left host len (fun h => (staged h).1),
   replacement_ok.execute fast_supported wire steps cells frames calls right host len
    (fun h => (staged h).2)⟩

end Lorenz.Library.Receive
