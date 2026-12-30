import Lorenz.Wasm.DirectInvoke

/-!
# Independent frame trace for the Python and Node comparison

Each line supplies the host reply, the four grants and the wire words.
No source plan or path charge is available to the interpreter.
-/
open Lorenz.Wasm

private def observe (bytes : ByteArray) (fuel : Nat) (line : String) : IO Unit := do
  let some (reply :: steps :: cells :: frames :: calls :: xs) :=
    (line.trimAscii.toString.splitOn " ").mapM String.toNat?
    | throw (IO.userError "expected a reply, four grants and optional words")
  let params := [xs.length,steps,cells,frames,calls].map (BitVec.ofNat 32)
  let input := xs.toArray
  let mem i := BitVec.ofNat 32 (input[i]?.getD 0xaaaaaaaa)
  let some (.returned status sent,c) := Direct.invoke fuel bytes "run" params mem (fun _ => reply != 0)
    | throw (IO.userError s!"instruction execution failed for {params}")
  let payload := (sent.map fun vs => toString (vs.map BitVec.toNat)).getD "null"
  IO.println s!"[{status.toNat},{payload},{c.ops},{c.stack},{c.control}]"

def main (args : List String) : IO Unit := do
  let [file,budget] := args | throw (IO.userError "expected a module and fuel")
  let some n := budget.toNat? | throw (IO.userError "invalid fuel")
  let bytes ← IO.FS.readBinFile file
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    observe bytes n line
