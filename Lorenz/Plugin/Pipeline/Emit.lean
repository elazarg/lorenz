import Lorenz.Plugin.Pipeline.Image
import Lorenz.Plugin.Emit

/-! Admit the entire route before calling any helper. Each producer returns
the flag below the length, so the wrapper reuses one local for every edge. -/
namespace Lorenz.Plugin.Pipeline
open Emit

private def call (out : ByteArray) (a : Call) (index : Nat) :=
  Wasm.putNat ((a.args.foldl getLocal out).push 0x10) index

private def calls (middle : Nat) : Route → Nat → ByteArray → ByteArray
  | .last a, index, out => (call out a index).push 0x0b
  | .more a tail, index, out =>
    let result := localSet (call out a index) middle
    calls middle tail (index+1) (exitIf (result.push 0x45) 1)

private def helpers : Route → List Definition
  | .last a =>
    let p := a.plan
    [⟨p.arity,1,Emit.settle p (runBody p (prelude p))⟩]
  | .more a tail =>
    let p := a.plan
    let out := runBody p (prelude p)
    let body := (getLocal (getLocal out p.result) p.slots).push 0x0b
    ⟨p.arity,2,body⟩ :: helpers tail

def emit (m : Image) : ByteArray :=
  let wrapper := calls m.middle m.route 2 (gates m.gate m.saves)
  assemble m.gate wrapper (helpers m.route) (some (4 * m.last.scratch))

end Lorenz.Plugin.Pipeline
