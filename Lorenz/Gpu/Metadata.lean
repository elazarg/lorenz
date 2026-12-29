import Lorenz.Gpu.MsgPack
import Lorenz.Gpu.Model

/-!
# Metadata for a single gfx90a map

Recognize the ordered MessagePack schema produced by LLVM 21. Every key
and array length is checked. This avoids ambiguous duplicate fields and
lets us reject unsupported ABI revisions and argument kinds. The reported
register counts still have to agree with the descriptor and symbol table.
-/
namespace Lorenz.Gpu.Elf

structure Metadata where
  kernel : Kernel
  threads : Nat
  arity : Nat
  vgprSpills : Nat
  sgprSpills : Nat
  kernargBytes : Nat
  deriving Repr, DecidableEq

def Metadata.hasHidden (m : Metadata) : Bool := decide (m.kernargBytes > 8 * (m.arity + 1))

namespace Metadata
open MsgPack

private def field (key : String) : Reader Nat := do
  expect key
  nat

private def value (key : String) (expected : Nat) : Reader Unit := do
  need ((← field key) == expected) s!"expected {key}={expected}"

/-- LLVM can omit the entire hidden suffix after optimization. The
unoptimized ABI appends a 256-byte block, with these fixed offsets. -/
private def hidden : List (String × Nat × Nat) := [
  ("block_count_x",0,4), ("block_count_y",4,4), ("block_count_z",8,4),
  ("group_size_x",12,2), ("group_size_y",14,2), ("group_size_z",16,2),
  ("remainder_x",18,2), ("remainder_y",20,2), ("remainder_z",22,2),
  ("global_offset_x",40,8), ("global_offset_y",48,8), ("global_offset_z",56,8),
  ("grid_dims",64,2), ("hostcall_buffer",80,8), ("multigrid_sync_arg",88,8),
  ("heap_v1",96,8), ("default_queue",104,8), ("completion_action",112,8),
  ("queue_ptr",200,8)]

private def arguments : Reader (Nat × Nat) := do
  let n ← arraySize
  need (0 < n && n ≤ 65 + hidden.length) "expected up to 64 input arrays and one output"
  for i in [:min n 65] do
    mapOf 6
    expect ".actual_access"
    let access ← string
    let output := access == "write_only"
    need (output || access == "read_only") "expected read_only input or write_only output"
    expect ".address_space"
    expect "global"
    expect ".name"
    expect (if output then "out" else s!"in{i}")
    value ".offset" (8*i)
    value ".size" 8
    expect ".value_kind"
    expect "global_buffer"
    if output then
      let offset := 8*(i+1)
      if n == i+1 then return (i,offset)
      need (n == i+1+hidden.length) "unsupported hidden arguments"
      for (name,start,size) in hidden do
        mapOf 3
        value ".offset" (offset+start)
        value ".size" size
        expect ".value_kind"
        expect ("hidden_" ++ name)
      return (i,offset+256)
  reject "missing output pointer"

private def parse : Reader Metadata := do
  mapOf 3
  expect "amdhsa.kernels"
  arrayOf 1
  mapOf 16
  value ".agpr_count" 0
  expect ".args"
  let (arity,kernargBytes) ← arguments
  let groupBytes ← field ".group_segment_fixed_size"
  value ".kernarg_segment_align" 8
  value ".kernarg_segment_size" kernargBytes
  let threads ← field ".max_flat_workgroup_size"
  need (0 < threads && threads ≤ 1024) "unsupported group size"
  expect ".name"
  expect "run"
  let privateBytes ← field ".private_segment_fixed_size"
  expect ".reqd_workgroup_size"
  arrayOf 3
  let x ← nat
  let y ← nat
  let z ← nat
  need (x == threads && y == 1 && z == 1) "expected a fixed one-dimensional group"
  let sgprs ← field ".sgpr_count"
  let sgprSpills ← field ".sgpr_spill_count"
  expect ".symbol"
  expect "run.kd"
  expect ".uses_dynamic_stack"
  need (!(← bool)) "dynamic stack"
  let vgprs ← field ".vgpr_count"
  let vgprSpills ← field ".vgpr_spill_count"
  value ".wavefront_size" 64
  expect "amdhsa.target"
  expect "amdgcn-amd-amdhsa--gfx90a"
  expect "amdhsa.version"
  arrayOf 2
  let major ← nat
  let minor ← nat
  need (major == 1 && minor == 2) "expected metadata version 1.2"
  need (0 < vgprs && vgprs ≤ 256 && 0 < sgprs && sgprs ≤ 112) "invalid register count"
  return ⟨⟨64,vgprs,sgprs,privateBytes,groupBytes⟩,threads,arity,vgprSpills,sgprSpills,kernargBytes⟩

def decode (bytes : ByteArray) := MsgPack.read parse bytes

end Metadata
end Lorenz.Gpu.Elf
