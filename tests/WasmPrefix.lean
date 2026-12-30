import Proofs.BookingGate
import Lorenz.Plugin.Emit

/-! Exercise the compiled prefix parser on the exact deployment bytes.
The theorem in `Proofs.BookingGate` covers all unmodified requests. -/
open Lorenz Lorenz.Wasm Lorenz.Plugin Lorenz.Library.Booking

private def check (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError msg)

private def observe : Prefix.Trace → Option (Option Word × Cost × Word)
  | some (.returned status,c) => some (some status,c,0)
  | some (.next w [],c) => some (none,c,w 21)
  | _ => none

private def request (bytes : ByteArray) (n h : Nat) : IO Unit := do
  let x := BitVec.ofNat 32 n
  let y := BitVec.ofNat 32 h
  let q := threshold n h
  for b in [q, {q with steps := q.steps-1}, {q with cells := q.cells-1},
      {q with frames := 0}, ⟨0,0,0⟩, ⟨2^32-1,2^32-1,2^32-1⟩] do
    let steps := BitVec.ofNat 32 b.steps
    let cells := BitVec.ofNat 32 b.cells
    let frames := BitVec.ofNat 32 b.frames
    let vs := [x,steps,cells,frames,0,y,37]
    let wanted := observe (gateResult x y 37 steps cells frames 0)
    check (observe (Prefix.invoke bytes "run2" 58 vs) = wanted)
      s!"wrong admission or charge at ({n},{h}): {vs}"

private def deployment (bytes : ByteArray) (plan : Plan) : IO Unit := do
  check (GateCode.checked plan bytes) "valid prefix rejected"
  for (n,h) in [(0,0),(1,2),(3,0),(3,4),(9600,128),(9601,128),(0,129),
      (2^31,0),(0,2^32-1),(2^32-1,2^32-1)] do
    request bytes n h
  -- The first 208 bytes contain the header, all sections through the
  -- local declarations, and the complete admission path, arms included.
  for i in [:208] do
    for bit in [:8] do
      let bad := bytes.set! i (bytes[i]! ^^^ (1 <<< UInt8.ofNat bit))
      check (!decide (GateCode.checked plan bad)) s!"undetected bit change {bit} at byte {i}"
  check ((Prefix.decode bytes "run" 58).toOption.isNone) "wrong export accepted"
  check (Prefix.invoke bytes "run2" 58 [] |>.isNone) "wrong arity accepted"
  for cut in [:bytes.size] do
    check ((Prefix.decode (bytes.extract 0 cut) "run2" 58).toOption.isNone)
      s!"accepted truncation at {cut}"
  -- Wrong signature or name, imported function in place of the definition, unknown
  -- local, malformed block type, missing else and early end of function.
  for (i,b) in [(24,0x7e),(39,0xff),(67,0),(87,22),(96,0x41),(99,0x0b),(86,0x0b)] do
    check ((Prefix.decode (bytes.set! i b) "run2" 58).toOption.isNone)
      s!"decoded malformed module at {i}"
  -- Even an unread arm may not call, load or store.
  for op in [0x10,0x28,0x36] do
    check ((Prefix.decode (bytes.set! 97 op) "run2" 58).toOption.isNone)
      s!"decoded effect {op} in an arm"
  -- A changed comparison can still execute. The checked relation must
  -- detect its new meaning at an exact grant.
  let vs : List Word := [0,68,0,1,0,0,37]
  let short := bytes.set! 169 0x4d
  check (observe (Prefix.invoke short "run2" 58 vs) = some (some 0,charges.steps,0))
    "failed to execute changed unsigned comparison"
  check (Prefix.invoke (bytes.set! 86 0x21) "run2" 58 vs |>.isNone)
    "local.set underflow ignored"
  -- The local's unsigned index and a signed status word can both be
  -- padded legally. Adjust the function and code section lengths too.
  for i in [87,130] do
    let padded := (bytes.extract 0 i).push 0x80 ++ bytes.extract i bytes.size
    let padded := (padded.set! 78 (bytes[78]!+1)).set! 81 (bytes[81]!+1)
    check ((read plan padded).isOk) s!"rejected padded immediate at {i}"
  -- The suffix belongs to the whole-module checker.
  let suffix := bytes.set! 208 0x10
  check (GateCode.checked plan suffix) "prefix examined the suffix"
  check ((read plan suffix).toOption.isNone) "whole-module check skipped a changed body"

private def publications : IO Unit := do
  let ports : Ports := ⟨"send",["fallback","last"]⟩
  let p := first.plan
  for k in [Packing.words,.bytes,.byteInput] do
    let bytes := Emit.modulePorts ports k p
    check ((readPorts ports k p bytes).isOk) "direct publication layout rejected"
    check (!decide (GateCode.checked p bytes k)) "wrong import list accepted"
    let name := k.exportName p
    let vs : List Word := [0,67,0,1,1,0,37]
    check (observe (Prefix.invoke bytes name 58 vs) = some (some 0,charges.steps,0))
      "wrong entry after three imports"
    if k ≠ .bytes then
      check ((certifyPorts ports k first.certificate.toPrepared bytes).isOk)
        "failed to certify mixed-width or word publication"

def main : IO Unit := do
  publications
  deployment fusedBytes first.plan
  deployment separateBytes second.plan
  IO.println "Warehouse admission checked on both images and 3,328 single-bit mutations"
