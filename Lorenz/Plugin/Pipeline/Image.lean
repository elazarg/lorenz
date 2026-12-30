import Lorenz.Plugin.Plan
import Lorenz.Plugin.Saves

/-! A nonempty sequence of private calls. Each helper reads a specified
list of wrapper locals. All but the final helper return a flag and length.
The wrapper reuses its first free local for each successive length. -/
namespace Lorenz.Plugin.Pipeline

structure Call where
  plan : Plan
  args : List Nat
  deriving DecidableEq, Repr

def Call.params (a : Call) := a.plan.arity - (4 + a.plan.readers)

inductive Route where
  | last (a : Call)
  | more (a : Call) (tail : Route)
  deriving DecidableEq, Repr

def Route.start : Route → Call
  | .last a | .more a _ => a

def Route.finish : Route → Call
  | .last a => a
  | .more _ tail => tail.finish

def Route.locals : Route → Nat
  | .last a => a.plan.locals
  | .more a tail => max a.plan.locals tail.locals

structure Image where
  gate : Plan
  saves : Batches
  route : Route
  deriving DecidableEq, Repr

abbrev Image.middle (m : Image) := m.gate.arity
abbrev Image.first (m : Image) := m.route.start.plan
abbrev Image.last (m : Image) := m.route.finish.plan

end Lorenz.Plugin.Pipeline
