import Proofs.AllowanceRowsQueries
import Lorenz.Plugin.Pipeline.Emit

/-! Test the executable decoders with reordered function indices, changed
guards, legal integer padding and the input boundary where prices change. -/
open Lorenz Lorenz.Wasm Lorenz.Plugin
open Lorenz.Library.Allowance (spec)
open Lorenz.Library.Allowance.Records (bytes certificate plan)
open Lorenz.Library.Allowance.Records.Gate (fee fragments saved)

private def check (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError msg)

private def checked (data : ByteArray) : Bool :=
  decide (Prefix.decodeWrapper data "run" 64 = some (plan.wrapper {} (some spec)))

private def grants (n : Nat) : IO Unit := do
  let length := BitVec.ofNat 32 n
  let rows := n / 2
  let time := (32*rows + 80)*rows + 37 + 4 * min 256 rows
  let space := n + 6*rows
  for (s,c,f) in [(time,space,1),(time-1,space,1),(time,space-1,1),(time,space,0),
      (0,0,0),(2^32-1,2^32-1,2^32-1)] do
    let steps := BitVec.ofNat 32 s
    let cells := BitVec.ofNat 32 c
    let frames := BitVec.ofNat 32 f
    let vs := [length,steps,cells,frames,0,0xffffffff]
    let due := fee n steps cells frames
    let ok := n ≤ 512 && time ≤ s && space ≤ c && 0 < f
    match Prefix.invokeWrapper bytes "run" 64 vs with
    | some (.returned v,pay) =>
      check (!ok && v == 0 && decide (pay = due)) s!"wrong refusal for {vs}"
    | some (.next w [],pay) =>
      check (ok && w 6 == saved length && w 4 == 0 && w 5 == 0xffffffff && decide (pay = due))
        s!"wrong continuation for {vs}"
    | _ => throw (IO.userError s!"unexpected trap or stack for {vs}")

private def typed : IO Unit := do
  -- Additional publications shift all private indices. The lookup
  -- still has the last imported index and two i32 results.
  let ports : Ports := ⟨"write",["backup","last"]⟩
  let plain := Pipeline.emitPorts ports plan
  let typed := Pipeline.emitLookup ports spec plan
  check ((Pipeline.certifyPorts ports certificate.toPrepared plain).isOk)
    "ordinary pipeline rejected"
  check ((Pipeline.certifyPorts ports certificate.toPrepared typed (some spec)).isOk)
    "lookup after fallbacks rejected"
  check (Prefix.decodeWrapper plain "run" 64 = some (plan.wrapper ports none))
    "wrong ordinary pipeline entry"
  check (Prefix.decodeWrapper typed "run" 64 = some (plan.wrapper ports (some spec)))
    "wrong typed pipeline entry"
  check (Prefix.segments typed "run" 64 10 =
    some (Lookup.Guards.interval spec [0,1,2,3,4,5] 5 6 3 512))
    "wrong private call or lookup index"
  check ((Pipeline.readPorts ports plan typed).toOption.isNone)
    "typed lookup accepted as a normal publication"

private def corruptions : IO Unit := do
  check (checked bytes) "literal wrapper rejected"
  check ((Prefix.decode bytes "run" 64).toOption.isNone) "multi-function module taken as direct"
  check ((Prefix.invokeWrapper bytes "run" 64 []).isNone) "wrong argument count accepted"
  check ((Prefix.segments bytes "run" 64 13).isNone) "query decoder crossed into a helper"
  for cut in [:bytes.size] do
    check (!checked (bytes.extract 0 cut)) s!"truncated wrapper accepted at {cut}"
  for i in [:276] do
    for bit in [:8] do
      let bad := bytes.set! i (bytes[i]! ^^^ (1 <<< UInt8.ofNat bit))
      check (!checked bad) s!"undetected gate bit {bit} at byte {i}"
  for i in [276:395] do
    for bit in [:8] do
      let bad := bytes.set! i (bytes[i]! ^^^ (1 <<< UInt8.ofNat bit))
      check (Prefix.segments bad "run" 64 10 ≠ fragments) s!"undetected query bit {bit} at byte {i}"
  -- Bad lookup type, import index, helper export, short wrapper body,
  -- forbidden nested load and incorrect private body size.
  for (i,b) in [(20,1),(88,0),(118,3),(142,1),(219,0x28),(408,0)] do
    check ((Prefix.decodeWrapper (bytes.set! i b) "run" 64).isNone)
      s!"malformed wrapper decoded at {i}"
  -- A changed query limit must alter the query interval while leaving
  -- the admission decisions and prices untouched.
  let changed := bytes.set! 310 0x81
  check (checked changed) "gate interpreter depended on the query loop"
  check ((Pipeline.readLookup {} spec plan changed).toOption.isNone)
    "full reader missed a changed query limit"
  -- Padded local.get 0 shifts the continuation and all helper bodies.
  let pad := (bytes.extract 0 148).push 0x80 ++ bytes.extract 148 bytes.size
  let pad := (pad.set! 139 (bytes[139]!+1)).set! 142 (bytes[142]!+1)
  check (checked pad && (Pipeline.readLookup {} spec plan pad).isOk)
    "legal padding rejected"
  check (Prefix.segments pad "run" 64 10 = fragments) "fixed query offsets"

def main : IO Unit := do
  for n in [0,1,2,3,6,127,255,256,510,511,512,513,2^31,2^32-1] do grants n
  typed
  corruptions
  IO.println "Typed admission and lookup checks passed with 3,160 single-bit mutations"
