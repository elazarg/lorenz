import V.Gpu.Instruction
import V.Gpu.Elf

/-!
# Decode a restricted integer map from gfx90a instructions

The entry ABI fixes kernarg in s[4:5], group x in s6 and lane x in v0.
Recognize instruction groups for the index, EXEC guard, pointer loads,
carry chains, global operations and waits. Between the last load and
the one store a bounded register file resolves pure arithmetic. Reject
any other memory operation or control flow. A metadata match alone
does not enter this grammar.

See the [MI200 ISA](https://www.amd.com/content/dam/amd/en/documents/instinct-tech-docs/instruction-set-architectures/instinct-mi200-cdna2-instruction-set-architecture.pdf)
for SOPK, VOP2, VOP3, SMEM and GLOBAL encodings.
-/
namespace V.Gpu.Native

structure Code where
  index : Index
  bound : Option Nat
  inputs : Nat
  value : Alu
  vgprs : Nat
  sgprs : Nat
  deriving Repr

namespace Read

private structure Cursor where
  bytes : ByteArray
  pos : Nat := 0

private abbrev Parser := StateT Cursor (Except String)

private def reject (reason : String) : Parser α := do
  throw s!"unsupported gfx90a code at byte {(← get).pos}: {reason}"

private def need (ok : Bool) (reason : String) : Parser Unit := do
  unless ok do reject reason

private def peek : Parser Nat := do
  let c ← get
  let some w := Elf.little c.bytes c.pos 4 | reject "truncated instruction"
  return w

private def take : Parser Nat := do
  let x ← peek
  modify fun c => { c with pos := c.pos + 4 }
  return x

private def words (label : String) (seq : List Nat) : Parser Unit := do
  for x in seq do
    need ((← peek) == x) s!"expected {label}"
    let _ ← take

/-- X dimension only. The shifted high operand and low thread-id bits
must be disjoint, checked later against the declared group width. -/
private def index : Parser Index := do
  let op ← take
  if op == 0xd2000000 then
    let src ← take
    let k := (src - 0x04010006) / 512
    need (k ≤ 10 && src == 0x04010006 + k*512) "unexpected v_lshl_or operands"
    return .shiftOr k
  let w := op - 0xb7860000
  need (0 < w && w ≤ 1024 && op == 0xb7860000 + w) "expected group multiply"
  words "v_add of group and thread" [0x68000006]
  return .mulAdd w

/-- Inactive lanes take no memory actions. The only early exit may
skip the entire remaining body, and only when EXEC is empty. -/
private def mask : Parser Nat := do
  let x ← take
  let n ← if x ≥ 0x7d980080 && x ≤ 0x7d9800c0 then pure (x - 0x7d980080)
    else do
      let v ← if x == 0xbe8000ff then take else do
        need (x ≥ 0xb0000000 && x < 0xb0008000) "expected unsigned guard bound"
        pure (x - 0xb0000000)
      words "v_cmp_gt on grid index" [0x7d980000]
      pure v
  words "s_and_saveexec with VCC" [0xbe80206a]
  let branch ← take
  let c ← get
  need (branch ≥ 0xbf880000 && branch < 0xbf888000 &&
    c.pos + (branch-0xbf880000)*4 + 4 == c.bytes.size) "expected s_cbranch_execz to s_endpgm"
  return n

/-- The first two pointers are loaded together. In a binary map the
third pointer occupies another SGPR pair. Preserve s6 until index use. -/
private def pointers (before : Bool) : Parser Nat := do
  words "kernarg pointer load" [0xc00a0002,0]
  if (← peek) == 0xbf800000 then
    words "delayed output pointer load" [0xbf800000,0xc0060102,16]
    return 4
  if (← peek) == 0xc0060202 then
    words "output pointer in s[8:9]" [0xc0060202,16]
    return 8
  if !before && (← peek) == 0xc0060182 then
    words "output pointer in s[6:7]" [0xc0060182,16]
    return 6
  return 2

/-- Read a global word at the address formed from a base pointer and
the 64-bit offset in v[0:1]. Preserve the offset for the next operation. -/
private def load (base dst : Nat) : Parser Unit :=
  words "address carry pair and global_load_dword"
    [0x7e060201 + base, 0x32040000 + base, 0x38060303, 0xdc508000, 0x007f0002 + dst*2^24]

private def outputAddress (base high : Nat) : Parser Unit :=
  words "output address carry pair" [0x32000000 + base,0x38020300 + high]

private structure Value where
  tree : Alu
  size : Nat

private structure File where
  live : List (Nat × Value)
  high : Nat
  reserved : Option Nat -- still needed for a delayed output carry

private def File.get (r : File) (i : Nat) : Parser Value := do
  let some v := r.live.lookup i | reject s!"uninitialized or reserved v{i}"
  return v

private def File.set (r : File) (i : Nat) (v : Value) (width := 1) : Parser File := do
  need (i ≥ 2 && i+width ≤ 256) "write to an address or out-of-range register"
  need (r.reserved.all fun k => k < i || k ≥ i + width) "overwrite of pending address"
  need (v.size ≤ 4096) "word expression too large"
  let rest := r.live.filter fun (k,_) => k < i || k ≥ i+width
  return {r with live := (i,v) :: rest, high := max r.high (i+width)}

private def operand (r : File) (n : Nat) (allowLiteral : Bool) : Parser Value := do
  if n ≥ 256 then return ← r.get (n-256)
  if 128 ≤ n && n ≤ 192 then return ⟨.lit (BitVec.ofNat 32 (n-128)),1⟩
  if 193 ≤ n && n ≤ 208 then return ⟨.lit (-(BitVec.ofNat 32 (n-192))),1⟩
  if n == 255 && allowLiteral then return ⟨.lit (BitVec.ofNat 32 (← take)),1⟩
  reject "unsupported register or literal"

private def binary (k : Op) (x y : Value) : Value :=
  ⟨.bin k x.tree y.tree, x.size + y.size + 1⟩

private def vector (r : File) (w : Nat) : Parser File := do
  let dst := w / 2^17 % 256
  let y := w / 512 % 256
  let x := w % 512
  -- VOP3B. Only the low result may be read, and the paired high
  -- register becomes unavailable even if it used to hold an input.
  if w / 256 == 0xd1e800 || w / 256 == 0xd28500 then
    let src ← take
    let a ← operand r (src%512) false
    let b ← operand r (src/512%512) false
    if w / 256 == 0xd28500 then
      need (src / 2^18 == 0) "unsupported v_mul_lo modifiers"
      return ← r.set (w%256) (binary .mul a b)
    let third := src / 2^18
    need (128 ≤ third && third ≤ 192) "unsupported v_mad_u64 addend or modifiers"
    let c ← operand r third false
    return ← r.set (w%256) ⟨.mad a.tree b.tree c.tree,a.size+b.size+c.size+2⟩ 2
  -- VOPC and V_CNDMASK must be adjacent. VCC is live between them.
  if w / 2^17 == 0x3ecc then
    need (128 ≤ x && x ≤ 192) "expected an inline unsigned comparison"
    let count ← r.get y
    let next ← take
    need (next / 2^25 == 0 && next%512 == 128) "expected v_cndmask with zero fallback"
    let v ← r.get (next / 512 % 256)
    return ← r.set (next/2^17%256)
      ⟨.mask (BitVec.ofNat 32 (x-128)) count.tree v.tree,count.size+v.size+4⟩
  let a ← operand r x true
  if w / 2^25 == 63 then
    if y == 1 then return ← r.set dst a
    if y == 43 then return ← r.set dst (binary .xor a ⟨.lit (BitVec.allOnes 32),1⟩)
    reject "unsupported VOP1"
  let b ← r.get y
  let result ← match w / 2^25 with
    | 16 => pure (binary .shr b a)
    | 18 => pure (binary .shl b a)
    | 19 => pure (binary .band a b)
    | 20 => pure (binary .bor a b)
    | 21 => pure (binary .xor a b)
    | 52 => pure (binary .add a b)
    | 53 => pure (binary .sub a b)
    | 54 => pure (binary .sub b a)
    | _ => reject "unsupported VOP2"
  r.set dst result

private def code : Parser Code := do
  let (i,n,base) ← if (← peek) == 0xc00a0002 then do
      let base ← pointers true
      pure (← index,none,base)
    else do
      let i ← index
      let n ← mask
      pure (i,some n,← pointers false)
  let two := base != 2
  words "64-bit word offset and scalar wait" [0x7e020280,0xd28f0000,0x00020082,0xbf8cc07f]
  if two then load 0 4
  load (if two then 2 else 0) 2
  let temp ← take
  let high := if temp == 0x7e060201 + base then 3 else 4
  need (high == 3 || (!two && temp == 0x7e080201 + base)) "unexpected address temporary"
  let early := (← peek) == 0x32000000 + base
  if early then outputAddress base high
  words "s_waitcnt vmcnt(0)" [0xbf8c0f70]
  let inputs : List (Nat × Value) := if two then [(4,⟨.arg 0,1⟩),(2,⟨.arg 1,1⟩)]
    else [(2,⟨.arg 0,1⟩)]
  let mut r : File := ⟨inputs,if two then 5 else high+1,if early then none else some high⟩
  for _ in [:129] do
    let w ← peek
    if w == 0xdc708000 || (!early && w == 0x32000000 + base) then break
    r ← vector r (← take)
  unless early do outputAddress base high
  words "global_store_dword" [0xdc708000]
  let store ← take
  let dst := store / 256 % 256
  need (store == 0x007f0000 + dst*256) "unexpected store operands"
  let v ← r.get dst
  words "s_endpgm" [0xbf810000]
  let c ← get
  need (c.pos == c.bytes.size) "trailing instructions"
  -- Four special scalar registers include VCC and the XNACK mask.
  return ⟨i,n,if two then 2 else 1,v.tree,r.high,max 7 (base+2) + 4⟩

def decode (bytes : ByteArray) : Except String Code := do
  let (out,_) ← code.run ⟨bytes,0⟩
  return out

end Read

end V.Gpu.Native
