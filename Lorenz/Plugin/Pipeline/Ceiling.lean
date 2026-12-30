import Lorenz.Plugin.Pipeline.Meter
import Lorenz.Plugin.Pipeline.Layout

/-!
# Deployment and request ceilings for a pipeline

Every helper is bounded at its own limit. After the first call, reader
zero is bounded by the previous pass's published width. Packed layouts preserve each stage's local capacities, including
its private first input. For a specific request
we can use checked word limits and the linked body's actual scans.
-/
namespace Lorenz.Plugin.Pipeline
open Wasm (Cost Word)

/-- All admission tests on the path that enters the first helper. -/
def checks (p : Plan) (saves : Batches := {}) : Cost :=
  let early := appendCost (Memory.inputTest p) (Saves.cost saves.early)
  let work := appendCost early (Memory.priceTest p.steps.cost)
  let late := appendCost work (Saves.cost saves.late)
  appendCost (appendCost late (Memory.priceTest p.cells.cost)) Memory.wordTest

def bodyCeiling (p : Code) (limit stride : Nat) (prior : Option Nat)
    (shape : Option (List Nat)) (readers : Nat) (caps : List Nat) : Cost :=
  let base := p.inputCeiling limit readers
  let cap := if caps = [] then
      match prior with
      | none => base
      | some width => p.withInputs readers (fun i => if i = 0 then width else stride) base
    else p.withInputs readers (fun i => caps[i]?.getD limit) base
  match shape with
  | none => cap
  | some ns => p.withInputs readers (fun i => ns[i]?.getD 0) cap

/-- Bound the words handed to the next helper. The linked body can give
a tighter estimate than a uniform contract, for instance when only a
short index vector drives emissions from a large table. This refinement
affects only the request's guest cost. -/
def requestWidth (e : Entry) (ns : List Nat) (priced : List Word := []) : Nat :=
  let len := fun i : Nat => ns[i]?.getD 0
  min (e.handoffWidth ns priced) (e.provider.body.priceAt false (Stream.Scan.allowance len))

def Lowered.ceiling {c : Pipeline} (g : Plan) (s : Slots) (b : Buffers) (prior : Option Nat)
    (shape : Option (List Nat)) (priced : List Word) : Lowered c → Cost
  | @Lowered.last e a =>
    let work := bodyCeiling a.plan.body e.limit g.limit prior shape e.provider.readers.length e.caps
    (atCall a s b g.pages).settle work 1 1
  | @Lowered.more e _ a rest =>
    let k := e.provider.readers.length
    let work := bodyCeiling a.plan.body e.limit g.limit prior (shape.map (·.take k)) k e.caps
    let next := shape.map fun ns => requestWidth e (ns.take k) priced :: ns.drop k
    let tail := rest.ceiling g (s.next g.arity a.plan) b.next
      (some e.maxWidth) next (priced.drop e.provider.params.length)
    (atCall a s b g.pages).forward work tail

namespace Prepared
variable {c : Pipeline} (a : Prepared c)

def bound : Cost :=
  appendCost (checks a.gate a.saves) (a.code.ceiling a.gate (Slots.start a.gate) c.buffers none none [])

/-- Omit the words for a ceiling independent of the request arguments. -/
def boundAt (ns : List Nat) (priced : List Word := []) : Cost :=
  appendCost (checks a.gate a.saves)
    (a.code.ceiling a.gate (Slots.start a.gate) c.buffers none (some ns) priced)

end Prepared
end Lorenz.Plugin.Pipeline
