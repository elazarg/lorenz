import Lorenz.Wasm.Ceiling.Certificate

/-! Check the instruction reader on literal modules, including valid Wasm
outside the flat instruction subset. -/
namespace Lorenz.Wasm.Ceiling.Test

/- One import of type (i32) → i32, then run(i32, i64) → i32.
   The local groups add an i64 and two i32s. All lengths fit one byte. -/
private def sample (code : List UInt8) (index : UInt8 := 1) (first : UInt8 := 0x7f)
    (result : UInt8 := 0x7f) : ByteArray :=
  let body := [2,1,0x7e,2,0x7f] ++ code ++ [0x0b]
  ⟨⟨[0,97,115,109,1,0,0,0,
     1,12,2,0x60,1,0x7f,1,0x7f,0x60,2,first,0x7e,1,result,
     2,7,1,1,97,1,98,0,0,
     3,2,1,1,
     7,7,1,3,114,117,110,0,index,
     10,(body.length+2).toUInt8,1,body.length.toUInt8] ++ body⟩⟩

private def readRun (code : List UInt8) : Option Entry := (decode (sample code)).toOption

example : readRun [2,0x40,3,0x40,0x20,0,0x0d,1,0x0c,0,0x0b,0x0b,0x20,0,0x10,0] =
    some ⟨2,5,[.block,.loop,.get 0,.brIf 5,.br 2,.get 0,.opaqueOp 1 true]⟩ := by decide +kernel

example : readRun [0x20,1,0x42,0x7f,0x7c,0xa7,0x0f] =
    some ⟨2,5,[.get 1,.opaqueOp 0 true,.opaqueOp 2 true,.opaqueOp 1 true,.ret]⟩ := by decide +kernel

-- A recursive call, an imported export and two unacceptable signatures.
example : readRun [0x20,0,0x20,1,0x10,1] = none := by decide +kernel
example : (decode (sample [0x20,0] 0)).toOption = none := by decide +kernel
example : (decode (sample [0x41,0] 1 0x7e)).toOption = none := by decide +kernel
example : (decode (sample [0x20,1] 1 0x7f 0x7e)).toOption = none := by decide +kernel

-- Branches that discard operands, a branch to the function and a typed block.
example : readRun [2,0x40,0x41,1,0x0c,0,0x0b,0x20,0] = none := by decide +kernel
example : readRun [2,0x40,0x41,1,0x20,0,0x0d,0,0x1a,0x0b,0x20,0] = none := by decide +kernel
example : readRun [0x20,0,0x0c,0] = none := by decide +kernel
example : readRun [2,0x7f,0x20,0,0x0b] = none := by decide +kernel

-- A br to a loop revisits its first instruction, not the opener.
private def spin : Entry := ⟨2,5,[.loop,.br 1,.get 0]⟩

private theorem again (s : Frame) (pc : s.pc = 1) (k : Nat) :
    Prefix spin.code s k := by
  induction k with
  | zero => exact .nil s
  | succ k ih =>
    have op : spin.code[s.pc]? = some (.br 1) := by rw [pc]; rfl
    refine .step op 0 ?_ ih
    cases s
    subst_vars
    simp [act, Action.advance] at *

/-- There is no finite bound even if the host allows length zero only. -/
example (limit budget : Nat) :
    ¬Certified (sample [3,0x40,0x0c,0,0x0b,0x20,0]) limit budget := by
  intro h
  have parsed : readRun [3,0x40,0x0c,0,0x0b,0x20,0] = some spin := by decide +kernel
  have path : Prefix spin.code (initial [0,0]) (budget+1) :=
    .step (op := .loop) rfl 0 rfl (again ⟨1, (initial [0,0]).env, []⟩ rfl budget)
  have lt := h.prefix parsed 0 [0] (Nat.zero_le _) rfl path
  omega

end Lorenz.Wasm.Ceiling.Test
