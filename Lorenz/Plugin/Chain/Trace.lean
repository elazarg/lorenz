import Lorenz.Plugin.Chain.Meter

/-! Replay the selected plan on vectors. The memory theorem relates
this trace to both private calls and the single terminal publication. -/
namespace Lorenz.Plugin.Chain.Image
open Wasm (Word Cost)

def tally (m : Image) (rs : Stream.Readers) (args : List Word)
    (steps cells frames calls : Word) : Cost :=
  let g := Memory.gateMeter m.gate (initial rs args steps cells frames calls).env
  if g.1 = some true then
    let readers := rs.take m.first.readers
    let start := initial readers (args.take m.prefixArgs) steps cells frames calls
    let first := m.first.body.meter readers start
    let sent := first.1.getD start
    if sent.env m.first.result = 0 then m.invalidFee g.2 first.2
    else
      let rest := sent.output.reverse :: rs.drop m.first.readers
      let next := initial rest (args.drop m.prefixArgs) steps cells frames calls
      let last := m.last.body.meter rest next
      let flag := (last.1.getD next).env m.last.result
      m.finishFee g.2 first.2 last.2 flag calls
  else g.2

end Lorenz.Plugin.Chain.Image
