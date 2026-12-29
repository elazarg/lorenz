import Lorenz.QuotaBounds

/- Replay the portable estimate based only on exit balances, before
   checking which resources can reach a payment. The Python driver
   compares this control with the ordinary executable on the same files. -/
open Lorenz Lorenz.Named Lorenz.Store

private def predict (graph : List Modules.SourceFile) : Except String String := do
  let .ok root := Modules.elaborate graph | throw "failed to elaborate generated case"
  let .ok p := parsePool root | throw "failed to parse generated case"
  let exits := p.pool.work.flow (.known (.lit 0))
  let ranges := p.pool.grants.map fun g =>
    s!"{g.tag}={SpendRange.estimate p.pool.grants exits g.tag}"
  return String.intercalate "," ranges

def main (files : List String) : IO Unit := do
  for file in files do
    let graph ← IO.ofExcept (← Modules.graph file)
    IO.println (← IO.ofExcept (predict graph))
