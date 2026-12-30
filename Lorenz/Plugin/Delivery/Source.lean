import Lorenz.Plugin.Pipeline.Source
import Lorenz.Plugin.Delivery.Reserve

/-! A plugin may name an ordered sequence of publication imports. -/
namespace Lorenz.Plugin.Delivery
open Scalar.Parse

structure Client where
  source : Entry ⊕ Pipeline
  ports : Ports := {}

/-- Pay for all possible splits and attempts before the first pass. -/
def Client.priced (c : Client) : Entry ⊕ Pipeline :=
  match c.source with
  | .inl e => .inl (raiseEntry c.ports.reserve e)
  | .inr p => .inr (raisePipeline c.ports.reserve p)

def maxPorts := 16

private def destination : Parser String := do
  let n ← name
  if n == "with" || n == "else" then throw "expected a publication destination"
  return n

private def ports : Parser Ports := do
  unless ← accept "to" do return {}
  let first ← destination
  let mut rest := []
  for _ in [:maxPorts-1] do
    unless ← accept "else" do return ⟨first,rest.reverse⟩
    let next ← destination
    if first == next || rest.contains next then throw s!"duplicate publication destination '{next}'"
    rest := next :: rest
  if (← get).head? == some "else" then
    throw s!"a plugin accepts at most {maxPorts} publication destinations"
  return ⟨first,rest.reverse⟩

def parse (root : Modules.Project) : Except String Client :=
  Pipeline.readStages root fun chain => do
    let p ← ports
    match chain.val with
    | .last e => return ⟨if e.wordIndex.isSome then .inr (.last e) else .inl e,p⟩
    | .more e t => return ⟨.inr (.more e t),p⟩

end Lorenz.Plugin.Delivery
