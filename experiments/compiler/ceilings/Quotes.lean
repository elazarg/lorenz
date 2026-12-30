import Proofs.CeilingPrices

open Lorenz.Wasm.Ceiling

/- Read the prices from the definitions in the theorems. Match the same
literal bytes before sending a schedule to the test meter. -/
private def emit (dir : System.FilePath) (name : String) (bytes : ByteArray)
    (limit : Nat) (price : Nat → Nat) (_ : Priced bytes limit price) : IO Unit := do
  unless (← IO.FS.readBinFile (dir / (name ++ ".wasm"))) == bytes do
    throw <| IO.userError s!"wrong bytes for {name}"
  let table := (Array.range (limit + 1)).map price
  IO.println (Lean.toJson (name, table)).compress

def main (args : List String) : IO Unit := do
  let [dir] := args | throw <| IO.userError "expected a module directory"
  emit dir "frame-1" DecodeFrame.image 4096 DecodeFrame.price DecodeFrame.byLength
  emit dir "warehouse-1" OrderStock.image 9600 OrderStock.price OrderStock.byLength
  emit dir "7" BatchPayments.image 512 BatchPayments.price BatchPayments.byLength
