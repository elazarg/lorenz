import Lorenz.Gpu.Launch
import Lorenz.Scalar

/-! Allocation arithmetic, launch boundary cases and executable map laws. -/
namespace GpuModelTests
open Lorenz Lorenz.Gpu

-- Each of the five groups needs two waves, even when its second wave
-- holds only one lane. The final two grid positions are inactive.
private def shape : Shape := ⟨323,65⟩
private def kernel : Gpu.Kernel := ⟨64,9,17,1,513⟩
private def cap : Capacity := ⟨3,6,6144,192,1536,3072⟩
private def profile : Profile := ⟨8,16,512,4,cap⟩

example : shape.groups = 5 ∧ shape.lanes = 325 ∧ shape.waves 64 = 2 := by decide
example : shape.readBytes 3 = 3876 ∧ shape.writeBytes = 1292 := by decide
example : shape.perGroup kernel profile = ⟨1,2,2048,64,512,1024⟩ := by decide
example : shape.demand kernel profile 3 = cap := by decide
example : shape.residency kernel profile = 3 := by decide
example : shape.Feasible kernel profile 3 := by decide
example : ¬ shape.Feasible kernel profile 0 := by decide
example : ¬ shape.Feasible kernel profile 4 := by decide
example : (Shape.mk 1 65).residency kernel profile = 1 := by decide
example : (Shape.mk 0 65).residency kernel profile = 0 := by decide
example : (Shape.mk 5 0).residency kernel profile = 0 := by decide
example : ¬ (Shape.mk 1 1025).Valid := by decide
example : shape.residency {kernel with waveSize := 0} profile = 0 := by decide
example : shape.residency kernel {profile with groupGranule := 0} = 0 := by decide
example : ¬ kernel.Fits {kernel with waveSize := 32} := by decide
example : shape.Feasible {kernel with vgprs := 8, sgprs := 16} profile 3 :=
  Shape.Feasible.weaken (l := kernel) (by decide) (by decide)

private def smaller : List Capacity := [
  {cap with groups := 2}, {cap with waves := 5},
  {cap with vgprs := 6143}, {cap with sgprs := 191},
  {cap with privateBytes := 1535}, {cap with groupBytes := 3071}]

example : smaller.all (fun c => shape.residency kernel {profile with capacity := c} == 2) :=
  by decide

example : shape.residency {kernel with privateBytes := 0, groupBytes := 0}
    {profile with capacity := {cap with privateBytes := 0, groupBytes := 0}} = 3 := by decide

-- A representable item count can overflow the grid field after padding.
private def tooWide : Shape := ⟨2^32 - 1,128⟩
example : tooWide.Valid ∧ ¬ tooWide.Launchable := by decide
example : tooWide.residency kernel profile = 0 := by decide
private def last : Shape := ⟨2^32 - 1,1⟩
private def lastLane : Lane last := ⟨⟨2^32 - 2,by decide⟩,⟨0,by decide⟩⟩
private def top : Region last := ⟨2^64 - last.writeBytes,by decide,by decide⟩
example : last.Launchable := by decide
example : (top.address lastLane).toNat = 2^64 - 4 := by decide

-- Exercise decoded word code through the map model. Each input pair
-- adds the largest word to the index, wrapping to the previous index.
private def sample : IO Scalar.Helper := do
  let src := "sum(word x, word y) returns word steps infer { return x + y; }"
  let (h,[]) ← IO.ofExcept (Scalar.parseHelper [] (← IO.ofExcept (Scalar.lex src)))
    | throw (IO.userError "unexpected tokens after addition")
  return h

def checkMap : IO Unit := do
  let h ← sample
  let original ← IO.ofExcept (Wasm.Kernel.source h)
  let m : Wasm.Module := ⟨2,.ret (.bin .add (.get 0) (.get 1)),.empty⟩
  let bytes := m.encode
  let c ← IO.ofExcept (Wasm.Kernel.validate original bytes)
  for n in [1,31,32,33,64,65,99,128,129,323] do
    let s : Shape := ⟨n,32⟩
    if ok : s.Launchable then
      let x : Launch.Inputs s h :=
        ⟨fun j i => if j.val = 0 then BitVec.ofNat 32 i.val else 4294967295⟩
      let lanes := Launch.grid ok.1
      let actual := Launch.run bytes c.bill x lanes
      unless actual = some (Launch.trace x) do throw (IO.userError "map trace mismatch")
      let some actions := actual | throw (IO.userError "missing effects")
      for lane in lanes, a in actions do
        if active : lane.index < s.items then
          let index := BitVec.ofNat 32 lane.index
          unless a = .store ⟨_,active⟩ [index,4294967295] (index - 1) do
            throw (IO.userError "wrong map result or argument order")
          if (Launch.step bytes {c.bill with ops := c.bill.ops - 1} x lane).isSome then
            throw (IO.userError "underfunded active lane ran")
        else
          unless a = .idle && (Launch.step .empty c.bill x lane == some .idle) do
            throw (IO.userError "inactive lane touched data or required a scalar call")
      let reverse := Launch.run bytes c.bill x lanes.reverse
      unless reverse = some actions.reverse do throw (IO.userError "order dependence")
    else throw (IO.userError "invalid test grid")

end GpuModelTests

def main : IO Unit := do
  GpuModelTests.checkMap
  IO.println "GPU launch and resource laws passed"
