import Lorenz.Plugin.Pipeline.Image
import Lorenz.Plugin.Lookup.Spec
import Lorenz.Plugin.Emit

/-! Admit the entire route before calling any helper. Each producer returns
the flag below the length, so the wrapper reuses one local for every edge. -/
namespace Lorenz.Plugin.Pipeline
open Emit

private def call (out : ByteArray) (a : Call) (index : Nat) :=
  Wasm.putNat ((a.args.foldl getLocal out).push 0x10) index

private def handoff (out : ByteArray) (a : Call) (index middle : Nat) :=
  let result := localSet (call out a index) middle
  exitIf (result.push 0x45) 1

private def calls (middle : Nat) : Route → Nat → ByteArray → ByteArray
  | .last a, index, out => (call out a index).push 0x0b
  | .more a tail, index, out =>
    calls middle tail (index+1) (handoff out a index middle)

private def fieldAddress (out : ByteArray) (field : Nat) :=
  let index := (lit (getLocal out 0) field).push 0x6a
  (lit index 2).push 0x74

/-- After the first handoff, local zero is free for the record cursor.
Keep the destination address below the lookup's two results. The presence
test consumes the flag and leaves the value ready for the store. -/
private def fill (out : ByteArray) (s : Lookup.Spec) (port middle base : Nat) :=
  let rem := (lit (getLocal out middle) s.stride).push 0x70
  let rows := (lit (getLocal rem middle) s.stride).push 0x6e
  let checked := exitIf (lit rows s.limit ++ ByteArray.mk #[0x4b,0x72]) 1
  let start := localSet (lit checked 0) 0 ++ ByteArray.mk #[0x02,0x40,0x03,0x40]
  let test := getLocal (getLocal start 0) middle ++ ByteArray.mk #[0x46,0x0d,1]
  let funded := exitIf ((getLocal test 4).push 0x45) 2
  let paid := localSet ((lit (getLocal funded 4) 1).push 0x6b) 4
  let dst := fieldAddress paid s.slot
  let key := Wasm.putNat (fieldAddress dst s.key ++ ByteArray.mk #[0x28,2]) (4 * base)
  let reply := Wasm.putNat (key.push 0x10) port
  let value := exitIf (reply.push 0x45) 5
  let stored := Wasm.putNat (value ++ ByteArray.mk #[0x36,2]) (4 * base)
  let next := localSet ((lit (getLocal stored 0) s.stride).push 0x6a) 0
  next ++ ByteArray.mk #[0x0c,0,0x0b,0x0b]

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

/-- Insert exactly one lookup loop between the first two stages. -/
def emitLookup (ports : Ports) (s : Lookup.Spec) (m : Image) : ByteArray :=
  if ports.names.contains s.name then .empty else
  match m.route with
  | .last _ => .empty
  | .more a tail =>
    let first := ports.count + 2
    let out := handoff (gates m.gate m.saves) a first m.middle
    let rows := fill out s ports.count m.middle a.plan.scratch
    let wrapper := calls m.middle tail (first+1) rows
    assembleImports ports (some s.name) .words m.gate wrapper (helpers ports m.route)
      (some (4 * m.last.scratch))

end Lorenz.Plugin.Pipeline
