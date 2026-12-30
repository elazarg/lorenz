import Lorenz.Plugin.Pipeline.Meter
import Lorenz.Plugin.Pipeline.Layout

/-!
# Deployment and request ceilings for a pipeline

Every helper is bounded at its own limit. After the first call, reader
zero is bounded by the previous pass's published width. All remaining
external readers still fit the original stride. A request can tighten
both bounds by propagating widths for its supplied lengths.
-/
namespace Lorenz.Plugin.Pipeline
open Wasm (Cost)

/-- All admission tests on the path that enters the first helper. -/
def checks (p : Plan) : Cost :=
  let time := appendCost (Memory.inputTest p) (Memory.priceTest p.steps.cost)
  appendCost (appendCost time (Memory.priceTest p.cells.cost)) Memory.wordTest

def bodyCeiling (p : Code) (limit stride : Nat) (prior : Option Nat)
    (shape : Option (List Nat)) : Cost :=
  let base := p.ceiling limit
  let cap := match prior with
    | none => base
    | some width => p.withPaths (fun i => if i = 0 then width else stride) base
  match shape with
  | none => cap
  | some ns => p.withPaths (fun i => ns[i]?.getD 0) cap

def Lowered.ceiling {c : Pipeline} (g : Plan) (s : Slots) (b : Buffers) (prior : Option Nat)
    (shape : Option (List Nat)) : Lowered c → Cost
  | @Lowered.last e a =>
    let work := bodyCeiling a.plan.body e.limit g.limit prior shape
    (atCall a s b g.pages).settle work 1 1
  | @Lowered.more e _ a rest =>
    let k := e.provider.readers.length
    let work := bodyCeiling a.plan.body e.limit g.limit prior (shape.map (·.take k))
    let next := shape.map fun ns => e.provider.widthAt (ns.take k) :: ns.drop k
    let tail := rest.ceiling g (s.next g.arity a.plan) b.next
      (some (e.provider.width e.limit)) next
    (atCall a s b g.pages).forward work tail

namespace Prepared
variable {c : Pipeline} (a : Prepared c)

def bound : Cost :=
  appendCost (checks a.gate) (a.code.ceiling a.gate (Slots.start a.gate) c.buffers none none)

def boundAt (ns : List Nat) : Cost :=
  appendCost (checks a.gate)
    (a.code.ceiling a.gate (Slots.start a.gate) c.buffers none (some ns))

end Prepared
end Lorenz.Plugin.Pipeline
