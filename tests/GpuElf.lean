import Lorenz.Gpu.Elf

/-! Metadata controls run without LLVM. Passing one or more generated
HSACO files exercises both ELF views, symbol tables and descriptor. -/
namespace GpuElfTests
open Lorenz.Gpu

private def byte (n : Nat) := ByteArray.mk #[n.toUInt8]
private def str (s : String) := byte (0xa0+s.utf8ByteSize) ++ s.toUTF8

/-- A zero-input map with one output pointer. -/
private def sample : ByteArray :=
  byte 0x83 ++ str "amdhsa.kernels" ++ byte 0x91 ++ ByteArray.mk #[0xde,0,16] ++
  str ".agpr_count" ++ byte 0 ++ str ".args" ++ byte 0x91 ++ byte 0x86 ++
  str ".actual_access" ++ str "write_only" ++ str ".address_space" ++ str "global" ++
  str ".name" ++ str "out" ++ str ".offset" ++ byte 0 ++ str ".size" ++ byte 8 ++
  str ".value_kind" ++ str "global_buffer" ++
  str ".group_segment_fixed_size" ++ ByteArray.mk #[0xcd,2,0] ++
  str ".kernarg_segment_align" ++ byte 8 ++ str ".kernarg_segment_size" ++ byte 8 ++
  str ".max_flat_workgroup_size" ++ ByteArray.mk #[0xcd,4,0] ++
  str ".name" ++ str "run" ++ str ".private_segment_fixed_size" ++ byte 4 ++
  str ".reqd_workgroup_size" ++ ByteArray.mk #[0x93,0xcd,4,0,1,1] ++
  str ".sgpr_count" ++ byte 11 ++ str ".sgpr_spill_count" ++ byte 0 ++
  str ".symbol" ++ str "run.kd" ++ str ".uses_dynamic_stack" ++ byte 0xc2 ++
  str ".vgpr_count" ++ byte 4 ++ str ".vgpr_spill_count" ++ byte 0 ++
  str ".wavefront_size" ++ byte 64 ++ str "amdhsa.target" ++ str "amdgcn-amd-amdhsa--gfx90a" ++
  str "amdhsa.version" ++ ByteArray.mk #[0x92,1,2]

private def flip (b : ByteArray) (n : Nat) := b.set! n (b[n]! ^^^ 1)

private def change (b : ByteArray) (key : String) : IO ByteArray := do
  let pat := key.toUTF8
  for n in [:b.size] do
    if b.extract n (n+pat.size) == pat then return flip b (n+pat.size)
  throw (IO.userError s!"missing test field {key}")

private def rejected (check : ByteArray → Except String α) (b : ByteArray) : IO Unit := do
  if let .ok _ := check b then throw (IO.userError "accepted altered GPU record")

def metadata : IO Unit := do
  let m ← IO.ofExcept (Elf.Metadata.decode sample)
  unless m == ⟨⟨64,4,11,4,512⟩,1024,0,0,0,8⟩ do throw (IO.userError "wrong metadata")
  let bad := rejected Elf.Metadata.decode
  for n in [:sample.size] do bad (sample.extract 0 n)
  bad (sample.push 0)
  bad (sample.set! 0 0xff)
  bad (ByteArray.mk (Array.replicate (MsgPack.maxBytes+1) 0))
  for key in [".agpr_count",".args",".actual_access",".address_space",".offset",".size",
      ".value_kind",".kernarg_segment_align",".kernarg_segment_size",".max_flat_workgroup_size",
      ".reqd_workgroup_size",".uses_dynamic_stack",".wavefront_size","gfx90","amdhsa.version"] do
    bad (← change sample key)
  for b in [ByteArray.empty,sample,ByteArray.mk (Array.replicate (Elf.maxBytes+1) 0)] do
    rejected Elf.decode b

private def little (b : ByteArray) (offset : Nat) : Nat :=
  b[offset]!.toNat + 256*b[offset+1]!.toNat + 65536*b[offset+2]!.toNat

def linked (b : ByteArray) : IO Unit := do
  let m ← IO.ofExcept (Elf.decode b)
  let sh := little b 40
  let off := fun i => little b (sh+i*64+24)
  let kd := off 6
  let entry := off 7
  unless m.descriptor == b.extract kd (kd+64) && m.code == b.extract entry (entry+m.code.size) do
    throw (IO.userError "wrong code or descriptor extraction")
  let bad := rejected Elf.decode
  for n in [0,63,511,kd,entry,sh,b.size-1] do bad (b.extract 0 n)
  bad (b.push 0)
  -- Identity, target features, executable segment, metadata and both
  -- symbol tables. A smaller declared register count in the same hardware
  -- allocation block must still fail the exact symbol cross-check.
  for i in [0,5,7,8,18,40,48,56,60,64+2*56+4,64+2*56+8,516,520,524,
      off 2+24+8,off 2+24+16,off 2+48+8,off 3,off 5+1,off 8,off 12+24*2+8,
      sh+7*64+24,entry+m.code.size-4,entry+m.code.size] do bad (flip b i)
  for i in [:64] do bad (flip b (kd+i))
  for key in [".vgpr_count",".sgpr_count",".kernarg_segment_size",".group_segment_fixed_size",
      ".private_segment_fixed_size",".uses_dynamic_stack",".offset","gfx90"] do
    bad (← change b key)
  if m.hasHidden then bad (← change b "hidden_queue_pt")
  -- Instruction equivalence is checked separately. ELF decoding must
  -- faithfully expose a changed payload instead of reconstructing it.
  if m.code.size > 4 then
    let changed ← IO.ofExcept (Elf.decode (flip b entry))
    unless changed.code == flip m.code 0 do throw (IO.userError "stale code bytes")

end GpuElfTests

def main (args : List String) : IO Unit := do
  GpuElfTests.metadata
  for path in args do GpuElfTests.linked (← IO.FS.readBinFile path)
  IO.println s!"GPU metadata checks passed, {args.length} linked objects tested"
