import Lorenz.Gpu.Validate

/-! Instruction schedules from LLVM 21 for a 1,001-item map. Replay and
mutate the words without a GPU or an installation of LLVM. The linked
object and the source result are separate obligations. -/
namespace GpuNativeTests
open Lorenz.Gpu.Native

private def encode (words : List Nat) : ByteArray := Id.run do
  let mut b := ByteArray.empty
  for w in words do
    for i in [:4] do b := b.push (w >>> (8*i)).toUInt8
  return b

private def header (skip : Nat) : List Nat :=
  [0xd2000000,0x04010e06,0xb00003e9,0x7d980000,0xbe80206a,0xbf880000+skip,
   0xc00a0002,0,0xc0060182,16,0x7e020280,0xd28f0000,0x00020082,0xbf8cc07f]

private def store := [0xdc708000,0x007f0200,0xbf810000]

-- Address of y is ready before the load of x. The order in which
-- the loads issue still determines which word is the first argument.
private def overlap := header 25 ++
  [0x7e060203,0x32040002,0x38060303,0x7e0a0201,0x32080000,0x380a0305,
   0xdc508000,0x067f0004,0xdc508000,0x077f0002,0x7e040207,0x32000006,
   0x38020302,0xbf8c0f70,0x68040d07] ++ store

private def serial (dst : Nat) :=
  [0x7e060201,0x32040000,0x38060303,0xdc508000,0x047f0002,
   0x7e060203,0x32040002,0x38060303,0xdc508000,dst*2^24+0x007f0002]

-- Compare and set a zero-or-one flag before the output carry chain.
private def flag := header 27 ++ serial 2 ++
  [0x7e060207,0xbf8c0f70,0x7d920504,0xd1000002,0x01a90280,0x32000006,0x38020303] ++ store

-- vmcnt(1), multiply-add, vmcnt(0), mask and XOR.
private def mixed := header 29 ++ serial 5 ++
  [0x7e0c0207,0x32000006,0x38020306,0xbf8c0f71,0xd1e80002,0x021d0704,
   0xbf8c0f70,0x26060a9f,0x2a040702] ++ store

private def accept (ws : List Nat) (expected : Alu) (vgprs : Nat) : IO Unit := do
  let c ← IO.ofExcept (Read.decode (encode ws))
  unless c = ⟨.shiftOr 7,some 1001,2,expected,vgprs,12⟩ do
    throw <| IO.userError s!"unexpected native decoding {repr c}"

private def replace (ws : List Nat) (a b : Nat) : IO (List Nat) := do
  unless ws.count a == 1 do throw <| IO.userError "ambiguous native mutation"
  return ws.replace a b

private def reject (ws : List Nat) (a b : Nat) (msg := "") : IO Unit := do
  match Read.decode (encode (← replace ws a b)) with
  | .ok _ => throw <| IO.userError s!"accepted invalid instruction {b}"
  | .error err => unless msg.isEmpty || err.contains msg do throw <| IO.userError err

def check : IO Unit := do
  let x := Alu.arg 0
  let y := Alu.arg 1
  accept overlap (.bin .add y x) 8
  accept flag (.bin .lt x y) 5
  let result := Alu.bin .xor (.mad x (.lit 3) (.lit 7)) (.bin .band (.lit 31) y)
  accept mixed result 7
  -- Move the low-word consumer with the pair. Only alignment rules out
  -- v[7:8]. The last legal pair is v[254:255], counting both registers.
  reject (← replace mixed 0x2a040702 0x2a040707) 0xd1e80002 0xd1e80007 "unaligned VGPR pair"
  accept (← replace (← replace mixed 0x2a040702 0x2a0407fe) 0xd1e80002 0xd1e800fe) result 256
  reject mixed 0xd1e80002 0xd1e800ff "out-of-range"
  -- Fixed tuples in the offset shift, global addresses, saved EXEC,
  -- scalar loads and multiply-add carry destination must also stay aligned.
  reject mixed 0xd28f0000 0xd28f0001
  reject mixed 0x00020082 0x00020282
  reject mixed 0x047f0002 0x047f0003
  reject mixed 0x007f0200 0x007f0201
  reject mixed 0xbe80206a 0xbe81206a
  reject mixed 0xc00a0002 0xc00a0082
  reject mixed 0xc0060182 0xc00601c2
  reject mixed 0xd1e80002 0xd1e80102
  let code ← IO.ofExcept (Read.decode (encode mixed))
  let im : Lorenz.Gpu.Elf.Image :=
    ⟨⟨⟨64,7,12,0,0⟩,128,2,0,0,24⟩, encode mixed, .empty, true⟩
  unless code.Compatible im do throw <| IO.userError "rejected matching native footprint"
  if code.Compatible {im with usesVcc := false} then
    throw <| IO.userError "accepted a missing VCC declaration"
  accept (← replace overlap 0x68040d07 0x1c040f06) (.extreme false x y) 8
  accept (← replace overlap 0x68040d07 0x1e040f06) (.extreme true x y) 8
  let fused := [0xd1fd0002,0x04090502]
  let timesFive := (flag.take 26 ++ fused ++ flag.drop 29).set 5 0xbf88001a
  accept timesFive (.bin .add (.bin .shl y (.lit 2)) y) 5
  reject timesFive 0x04090502 0x84090502 "modifiers"
  reject overlap 0xbf880019 0xbf880018 "s_cbranch_execz"
  reject overlap 0x32040002 0x32040000 "input address"
  reject overlap 0x067f0004 0x027f0004 "aliases second address"
  reject overlap 0x077f0002 0x067f0002 "pending first"
  reject overlap 0x7e040207 0x7e0c0207 "aliases pending load"
  reject overlap 0x38020302 0x38020303 "output address"
  reject flag 0x01a90280 0x01a90080 "zero, one and VCC"
  reject flag 0xd1000002 0xd1000003 "overwrite of address"
  reject mixed 0xbf8c0f71 0xbf8c0f72 "vmcnt(0)"
  reject mixed 0x021d0704 0x021d0705 "uninitialized"
  reject mixed 0xd1e80002 0xd1e80004 "pending load"
  reject mixed 0xbf8c0f70 0xbf8c0f71 "vmcnt(0)"
  reject mixed 0x26060a9f 0x2606069f "uninitialized"

end GpuNativeTests

def main : IO Unit := do
  GpuNativeTests.check
  IO.println "Checked native load scheduling, register liveness, ALU and malformed instructions"
