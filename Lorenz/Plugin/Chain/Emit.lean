import Lorenz.Plugin.Chain.Image
import Lorenz.Plugin.Emit

/-! The wrapper admits both passes before either can touch memory. The
producer leaves the flag below the length so only the length needs a local. -/
namespace Lorenz.Plugin.Chain
open Emit

private def call (out : ByteArray) (args : List Nat) (index : Nat) :=
  Wasm.putNat ((args.foldl getLocal out).push 0x10) index

private def wrapper (m : Image) :=
  let result := call (gates m.gate) m.firstArgs 2
  let valid := exitIf ((localSet result m.middle).push 0x45) 1
  (call valid m.lastArgs 3).push 0x0b

private def producer (p : Plan) :=
  let out := runBody p (prelude p)
  (getLocal (getLocal out p.result) p.slots).push 0x0b

def emit (m : Image) : ByteArray :=
  let consume := Emit.settle m.last (runBody m.last (prelude m.last))
  assemble m.gate (wrapper m)
    [⟨m.first.arity,2,producer m.first⟩, ⟨m.last.arity,1,consume⟩] (some (4 * m.last.scratch))

end Lorenz.Plugin.Chain
