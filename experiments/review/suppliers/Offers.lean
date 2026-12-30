import Lorenz.Plugin.Lookup.Source
import Lorenz.Plugin.Compare

/-! Diagnostics for the two public passes separately, even after a price refusal.
No result here authorizes a replacement. -/
open Lorenz Lorenz.Plugin

private def passes (path : String) : IO (Entry × Entry) := do
  let files ← IO.ofExcept (← Modules.graph path)
  let .ok project := Modules.elaborate files | throw (IO.userError "invalid project")
  let client ← IO.ofExcept (Lookup.parse project)
  let .inr (.more head (.last tail)) := client.priced | throw (IO.userError "expected two passes")
  return (head,tail)

def main (paths : List String) : IO Unit := do
  let [reference,trial] := paths | throw (IO.userError "expected two client paths")
  let (f,g) ← passes reference
  let (p,q) ← passes trial
  IO.println s!"{(f.compare p).isOk} {(g.compare q).isOk}"
