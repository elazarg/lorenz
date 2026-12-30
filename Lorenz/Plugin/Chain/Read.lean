import Lorenz.Plugin.Chain.Image
import Lorenz.Plugin.Read

/-! Check the arguments at every local.get and the callee at every call.
Only the consumer may use the publication import. -/
namespace Lorenz.Plugin.Chain
open Wasm.Read Binary

private def call (args : List Nat) (index : Nat) : Parser Unit := do
  for i in args do localGet i
  tag 0x10
  count index

private def wrapper (m : Image) : Parser Unit := do
  gates m.gate
  call m.firstArgs 2
  localSet m.middle
  tag 0x45
  returnIf 1
  call m.lastArgs 3
  tag 0x0b

private def producer (p : Plan) : Parser Unit := do
  prelude p
  runBody p
  localGet p.result
  localGet p.slots
  tag 0x0b

def read (m : Image) (bytes : ByteArray) : Except String Unit :=
  let consume := prelude m.last *> runBody m.last *> Binary.settle m.last
  checkModule m.gate (wrapper m)
    [⟨m.first.arity,2,producer m.first⟩, ⟨m.last.arity,1,consume⟩] (some (4 * m.last.scratch)) bytes

end Lorenz.Plugin.Chain
