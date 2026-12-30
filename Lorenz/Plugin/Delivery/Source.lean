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

/-- The first handoff may carry an operation on the producer's validated
records. All other stages and publication destinations share this parser. -/
def readWith (root : Modules.Project) (edge : Entry → Parser α) (accept : α → Client → Parser β) :
    Except String β :=
  Syntax.readWith root (fun e => do return (← edge e, ← Pipeline.checkedStages root e))
    fun (choice,chain) => do
      let p ← ports
      match chain.val with
      | .last e => accept choice ⟨if e.wordIndex.isSome then .inr (.last e) else .inl e,p⟩
      | .more e t => accept choice ⟨.inr (.more e t),p⟩

def parse (root : Modules.Project) : Except String Client :=
  readWith root (fun _ => pure ()) fun _ c => pure c

end Lorenz.Plugin.Delivery
