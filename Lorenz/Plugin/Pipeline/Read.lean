import Lorenz.Plugin.Pipeline.Image
import Lorenz.Plugin.Read

/-! Check every argument, call index and invalid exit against the route.
Only the last helper can invoke the publication imports. -/
namespace Lorenz.Plugin.Pipeline
open Wasm.Read Binary

private def call (a : Call) (index : Nat) : Parser Unit := do
  for i in a.args do localGet i
  tag 0x10
  count index

private def calls (middle : Nat) : Route → Nat → Parser Unit
  | .last a, index => do
    call a index
    tag 0x0b
  | .more a tail, index => do
    call a index
    localSet middle
    tag 0x45
    returnIf 1
    calls middle tail (index+1)

private def helpers (ports : Ports) : Route → List Definition
  | .last a =>
    let p := a.plan
    [⟨p.arity,1,prelude p *> runBody p *> Binary.settlePorts ports .words p⟩]
  | .more a tail =>
    let p := a.plan
    let body := do
      prelude p
      runBody p
      localGet p.result
      localGet p.slots
      tag 0x0b
    ⟨p.arity,2,body⟩ :: helpers ports tail

def readPorts (ports : Ports) (m : Image) (bytes : ByteArray) : Except String Unit :=
  let wrapper := gates m.gate m.saves *> calls m.middle m.route (ports.count + 1)
  checkModulePorts ports .words m.gate wrapper (helpers ports m.route)
    (some (4 * m.last.scratch)) bytes

def read (m : Image) (bytes : ByteArray) : Except String Unit :=
  readPorts {} m bytes

end Lorenz.Plugin.Pipeline
