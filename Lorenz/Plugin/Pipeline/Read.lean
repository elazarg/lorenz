import Lorenz.Plugin.Pipeline.Image
import Lorenz.Plugin.Lookup.Spec
import Lorenz.Plugin.Read

/-! Check every argument, call index and invalid exit against the route.
Only the last helper can invoke the publication imports. -/
namespace Lorenz.Plugin.Pipeline
open Wasm.Read Binary

private def call (a : Call) (index : Nat) : Parser Unit := do
  for i in a.args do localGet i
  tag 0x10
  count index

private def handoff (a : Call) (index middle : Nat) : Parser Unit := do
  call a index
  localSet middle
  tag 0x45
  returnIf 1

private def calls (middle : Nat) : Route → Nat → Parser Unit
  | .last a, index => do
    call a index
    tag 0x0b
  | .more a tail, index => do
    handoff a index middle
    calls middle tail (index+1)

private def fieldAddress (field : Nat) : Parser Unit := do
  localGet 0
  constant field
  tag 0x6a
  constant 2
  tag 0x74

/-- Check the entire shape test before any call, the debit before each
load, and the presence test before writing into the same record. -/
private def fill (s : Lookup.Spec) (port middle base : Nat) : Parser Unit := do
  localGet middle
  constant s.stride
  tag 0x70
  localGet middle
  constant s.stride
  tag 0x6e
  constant s.limit
  literal [0x4b,0x72]
  returnIf 1
  constant 0
  localSet 0
  literal [0x02,0x40,0x03,0x40]
  localGet 0
  localGet middle
  literal [0x46,0x0d]
  count 1
  localGet 4
  tag 0x45
  returnIf 2
  localGet 4
  constant 1
  tag 0x6b
  localSet 4
  fieldAddress s.slot
  fieldAddress s.key
  tag 0x28
  count 2
  count (4 * base)
  tag 0x10
  count port
  tag 0x45
  returnIf 5
  tag 0x36
  count 2
  count (4 * base)
  localGet 0
  constant s.stride
  tag 0x6a
  localSet 0
  tag 0x0c
  count 0
  literal [0x0b,0x0b]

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

def readLookup (ports : Ports) (s : Lookup.Spec) (m : Image) (bytes : ByteArray) :
    Except String Unit := do
  let .more a tail := m.route | throw "lookup requires at least two plugin stages"
  if ports.names.contains s.name then throw s!"lookup name '{s.name}' conflicts with a publication port"
  let first := ports.count + 2
  let wrapper := do
    gates m.gate m.saves
    handoff a first m.middle
    fill s ports.count m.middle a.plan.scratch
    calls m.middle tail (first+1)
  checkModuleImports ports (some s.name) .words m.gate wrapper (helpers ports m.route)
    (some (4 * m.last.scratch)) bytes

end Lorenz.Plugin.Pipeline
