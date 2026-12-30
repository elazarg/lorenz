import Lorenz.Plugin.Pipeline.Image
import Lorenz.Plugin.Lookup.Spec
import Lorenz.Plugin.Read
import Lorenz.Wasm.PrefixWrapper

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

def Route.signatures : Route → List Wasm.Prefix.Signature
  | .last a => [⟨a.plan.arity,1⟩]
  | .more a tail => ⟨a.plan.arity,2⟩ :: tail.signatures

def Image.gateCode (m : Image) := GateCode.code m.gate m.saves

/-- Reconstruct the expected signatures and gate from the image. The
independent decoder chooses the wrapper using the submitted bytes. -/
def Image.wrapper (m : Image) (ports : Ports) (lookup : Option Lookup.Spec) :
    Wasm.Prefix.Wrapper :=
  let p := m.gate
  ⟨⟨ports.names,p.arity,p.locals,p.pages,m.gateCode⟩,lookup.map Lookup.Spec.name,
    BitVec.ofNat 32 (4 * m.last.scratch),m.route.signatures⟩

private def checkGate (ports : Ports) (lookup : Option Lookup.Spec)
    (m : Image) (bytes : ByteArray) (body : Except String Unit) : Except String Unit :=
  match body with
  | .error err => .error err
  | .ok () =>
    if Wasm.Prefix.decodeWrapper bytes m.gate.exportName m.gateCode.length =
        some (m.wrapper ports lookup) then .ok ()
    else .error "decoded WebAssembly instructions disagree with the pipeline gate"

theorem checkGate_valid {ports : Ports} {lookup : Option Lookup.Spec} {m : Image}
    {bytes : ByteArray} {body : Except String Unit}
    (ok : checkGate ports lookup m bytes body = .ok ()) :
    Wasm.Prefix.decodeWrapper bytes m.gate.exportName m.gateCode.length =
      some (m.wrapper ports lookup) := by
  unfold checkGate at ok
  split at ok
  · contradiction
  · split at ok <;> first | assumption | contradiction

def readPorts (ports : Ports) (m : Image) (bytes : ByteArray) : Except String Unit :=
  let wrapper := gates m.gate m.saves *> calls m.middle m.route (ports.count + 1)
  checkGate ports none m bytes <|
    checkModulePorts ports .words m.gate wrapper (helpers ports m.route)
      (some (4 * m.last.scratch)) bytes

def read (m : Image) (bytes : ByteArray) : Except String Unit :=
  readPorts {} m bytes

private def lookupBody (ports : Ports) (s : Lookup.Spec) (m : Image)
    (a : Call) (tail : Route) (bytes : ByteArray) : Except String Unit := do
  if ports.names.contains s.name then throw s!"lookup name '{s.name}' conflicts with a publication port"
  let first := ports.count + 2
  let wrapper := do
    gates m.gate m.saves
    handoff a first m.middle
    fill s ports.count m.middle a.plan.scratch
    calls m.middle tail (first+1)
  checkModuleImports ports (some s.name) .words m.gate wrapper (helpers ports m.route)
    (some (4 * m.last.scratch)) bytes

def readLookup (ports : Ports) (s : Lookup.Spec) (m : Image) (bytes : ByteArray) :
    Except String Unit := do
  let .more a tail := m.route | throw "lookup requires at least two plugin stages"
  checkGate ports (some s) m bytes (lookupBody ports s m a tail bytes)

theorem readLookup_gate {ports : Ports} {s : Lookup.Spec} {m : Image} {bytes : ByteArray}
    (ok : readLookup ports s m bytes = .ok ()) :
    Wasm.Prefix.decodeWrapper bytes m.gate.exportName m.gateCode.length =
      some (m.wrapper ports (some s)) := by
  cases h : m.route with
  | last => simp [readLookup,h] at ok
  | more =>
    simp only [readLookup,h] at ok
    exact checkGate_valid ok

end Lorenz.Plugin.Pipeline
