import Lorenz.Plugin.Lookup.Meter
import Lorenz.Plugin.Pipeline.Machine

/-! Meter the first pass, in-place queries and the ordinary consumer
route on its actual inputs. As with ordinary pipelines, add the extra
publication visits from the receipt only after the first attempt. -/
namespace Lorenz.Plugin.Lookup
open Wasm (Word Cost)
open Pipeline (Route Image)

def balance (r : Scan α) (calls : Word) : Word := BitVec.ofNat 32 (r.remaining calls.toNat)

def handoff (r : Scan (List Word)) (rest : Route) (steps cells frames calls : Word)
    (rs : Stream.Readers) (args : List Word) : Cost :=
  match r.result with
  | .stop _ => r.charge
  | .done ys => appendCost r.charge (rest.tally steps cells frames (balance r calls) (ys :: rs) args)

def tallyRoute (s : Spec) (lookup : Host) (steps cells frames calls : Word)
    (rs : Stream.Readers) (args : List Word) : Route → Cost
  | .last _ => Memory.zero
  | .more a rest =>
    let left := rs.take a.plan.readers
    let init := initial left (args.take a.params) steps cells frames calls
    let v := a.plan.body.meter left init
    let out := v.1.getD init
    a.forward v.2 (if out.env a.plan.result = 0 then Memory.ret
      else handoff (fill s lookup out.output.reverse calls.toNat) rest steps cells frames calls
        (rs.drop a.plan.readers) (args.drop a.params))

def tally (s : Spec) (lookup : Host) (m : Image) (rs : Stream.Readers) (args : List Word)
    (steps cells frames calls : Word) : Cost :=
  let g := Memory.gateMeter m.gate (initial rs args steps cells frames calls).env m.saves
  if g.1 = some true then appendCost g.2 (tallyRoute s lookup steps cells frames calls rs args m.route)
  else g.2

def complete (cost : Cost) (r : Receipt) : Cost :=
  {cost with ops := cost.ops + r.publication.extraOps}

end Lorenz.Plugin.Lookup
