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

private def helpers (ports : Ports) : Route → List Definition
  | .last a =>
    let p := a.plan
    [⟨p.arity,1,Emit.settlePorts ports .words p (runBody p (prelude p))⟩]
  | .more a tail =>
    let p := a.plan
    let out := runBody p (prelude p)
    let body := (getLocal (getLocal out p.result) p.slots).push 0x0b
    ⟨p.arity,2,body⟩ :: helpers ports tail

def emitPorts (ports : Ports) (m : Image) : ByteArray :=
  let wrapper := calls m.middle m.route (ports.count + 1) (gates m.gate m.saves)
  assemblePorts ports .words m.gate wrapper (helpers ports m.route) (some (4 * m.last.scratch))

def emit (m : Image) : ByteArray := emitPorts {} m

end Lorenz.Plugin.Pipeline
