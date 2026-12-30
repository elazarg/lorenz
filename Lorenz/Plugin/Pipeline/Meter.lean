import Lorenz.Plugin.Pipeline.Image
import Lorenz.Plugin.MemoryMeter

/-!
# Cost of a sequence of private calls

A helper consumes all its arguments at the call. Its activation ends
before the next begins. Only the last helper has a publication path.
-/
namespace Lorenz.Plugin.Pipeline
open Wasm (Word Cost)

/-- Wrapper argument loads, call, then the helper's longest-reader prelude. -/
def Call.fee (a : Call) : Cost :=
  if a.plan.readers ≤ 1 then ⟨a.args.length + 1,a.args.length,0⟩
  else ⟨a.args.length + 1 + a.plan.longestOps,max a.args.length 2,1⟩

/-- Read flag and length, save length, test flag and branch. -/
def Call.forward (a : Call) (work rest : Cost) : Cost :=
  appendCost (appendCost (appendCost a.fee work) ⟨5,2,1⟩) rest

def Call.settle (a : Call) (work : Cost) (flag calls : Word) : Cost :=
  appendCost (appendCost a.fee work) (Memory.terminal flag calls)

/-- Meter the chosen private bodies with their actual input vectors.
An invalid intermediate incurs the return instruction and no later work. -/
def Route.tally (steps cells frames calls : Word) : Route → Stream.Readers → List Word → Cost
  | .last a, rs, args =>
    let s := initial rs args steps cells frames calls
    let v := a.plan.body.meter rs s
    a.settle v.2 ((v.1.getD s).env a.plan.result) calls
  | .more a rest, rs, args =>
    let left := rs.take a.plan.readers
    let s := initial left (args.take a.params) steps cells frames calls
    let v := a.plan.body.meter left s
    let out := v.1.getD s
    a.forward v.2 (if out.env a.plan.result = 0 then Memory.ret
      else rest.tally steps cells frames calls (out.output.reverse :: rs.drop a.plan.readers)
        (args.drop a.params))

def Image.tally (m : Image) (rs : Stream.Readers) (args : List Word)
    (steps cells frames calls : Word) : Cost :=
  let g := Memory.gateMeter m.gate (initial rs args steps cells frames calls).env m.saves
  if g.1 = some true then appendCost g.2 (m.route.tally steps cells frames calls rs args)
  else g.2

end Lorenz.Plugin.Pipeline
