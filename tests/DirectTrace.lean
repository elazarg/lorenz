import Lorenz.Wasm.DirectInvoke

/-!
# Independent instruction trace for the Python and Node comparison

Each line starts with the host reply and raw ABI parameters. A bar
introduces each staged region, given as a word offset and its contents.
No source plan or path charge is available to the interpreter.
-/
open Lorenz.Wasm

private def parse (s : String) : Option (Nat × Array Nat) := do
  let first :: rest ← (s.trimAscii.toString.splitOn " ").mapM String.toNat? | none
  return (first,rest.toArray)

private def observe (bytes : ByteArray) (name : String) (fuel : Nat) (line : String) : IO Unit := do
  let some ((reply,raw) :: blocks) := (line.splitOn "|").mapM parse
    | throw (IO.userError "expected a reply and ABI arguments followed by optional memory regions")
  let params := raw.toList.map (BitVec.ofNat 32)
  let mem (i : Nat) :=
    let word := blocks.findSome? fun (base,xs) => if i ≥ base then xs[i-base]? else none
    BitVec.ofNat 32 (word.getD 0xaaaaaaaa)
  let some (.returned status sent,c) := Direct.invoke fuel bytes name params mem (fun _ => reply != 0)
    | throw (IO.userError s!"instruction execution failed for {params}")
  let payload := (sent.map fun vs => toString (vs.map BitVec.toNat)).getD "null"
  IO.println s!"[{status.toNat},{payload},{c.ops},{c.stack},{c.control}]"

def main (args : List String) : IO Unit := do
  let [file,name,budget] := args | throw (IO.userError "expected a module, export name and fuel")
  let some n := budget.toNat? | throw (IO.userError "invalid fuel")
  let bytes ← IO.FS.readBinFile file
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    observe bytes name n line
