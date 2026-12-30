import Proofs.ReceiveInstructions

/-! Exercise full function decoding separately from the plan-guided
reader. The theorem for both unmodified modules is in ReceiveInstructions. -/
open Lorenz Lorenz.Wasm Lorenz.Plugin Lorenz.Library.Receive

private def check (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError msg)

private def mutations (image : ByteArray) (p : Plan) : IO Unit := do
  check (DirectPlan.Matches p image) "unmodified word image refused"
  for i in [:image.size] do
    check ((Direct.decode (image.extract 0 i) "run").toOption.isNone)
      s!"accepted truncation at {i}"
    for bit in [:8] do
      let bad := image.set! i (image[i]! ^^^ (1 <<< UInt8.ofNat bit))
      check (!decide (DirectPlan.Matches p bad)) s!"missed mutation {i}, bit {bit}"

private def sample (image : ByteArray) (fuel : Nat := 250) :
    Option (Nat × Option (List Word) × Cost) := do
  let mem (i : Nat) : Word := [42,0,0,7,0,1][i]?.getD 0xaaaa
  let some (.returned status sent,c) :=
    Direct.invoke fuel image "run" [6,59,12,1,1] mem (fun _ => true) | none
  return (status.toNat,sent,c)

def main : IO Unit := do
  check (sample bytes == some (4,some [42,0,7],⟨203,4,5⟩)) "original trace"
  check (sample fastBytes == some (4,some [42,0,7],⟨215,4,5⟩)) "alternate trace"
  check ((Direct.decode bytes "run2").toOption.isNone) "wrong name"
  check (Direct.invoke 250 bytes "run" [] (fun _ => 0) (fun _ => true) |>.isNone) "wrong arity"
  -- Bad block type, branch beyond the outer block, over-aligned load,
  -- invalid local, wrong import index and a missing final delimiter.
  for (i,b) in [(0x90,0x7f),(0x99,2),(0xa0,3),(0xa3,10),(0x128,1),(0x132,0x0f)] do
    check ((Direct.decode (bytes.set! i b) "run").toOption.isNone)
      s!"malformed function at {i}"
  -- A well-formed changed load sees different data. A redirected back
  -- edge keeps visiting the exit test until the recursion bound runs out.
  let moved := bytes.set! 0xa1 4
  check ((sample moved).map Prod.fst == some 1) "load offset ignored"
  check ((Direct.decode (bytes.set! 0x99 0) "run").isOk) "loop target refused"
  check ((sample (bytes.set! 0x99 0) 32).isNone) "loop label ignored"
  -- A padded legal branch depth has the same meaning. Adjust both sizes.
  let padded := (bytes.extract 0 0x99).push 0x81 ++ (bytes.set! 0x99 0).extract 0x99 bytes.size
  let padded := (padded.set! 0x4b 0xe7).set! 0x4e 0xe4
  check (DirectPlan.Matches original.plan padded) "padded branch refused"
  check (sample padded == sample bytes) "padded branch changed the operation count"
  mutations bytes original.plan
  mutations fastBytes replacement.plan
  IO.println s!"Checked both frame functions and {8*(bytes.size+fastBytes.size)} bit changes"
