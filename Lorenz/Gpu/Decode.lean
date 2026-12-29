import Lorenz.Gpu.Instruction
import Lorenz.Gpu.Elf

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
namespace Lorenz.Gpu.Native

structure Code where
  index : Index
  bound : Option Nat
  inputs : Nat
  value : Alu
  vgprs : Nat
  sgprs : Nat
  deriving DecidableEq, Repr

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

/-- Carry chain forming an input address without clobbering v[0:1]. -/
private def inputAddress (base lo : Nat) : Parser Unit := do
  let hi := lo + 1
  words "input address carry pair"
    [0x7e000201 + hi*2^17 + base, 0x32000000 + lo*2^17 + base, 0x38000300 + hi*2^17 + hi]

private def load (lo : Nat) : Parser Nat := do
  words "global_load_dword" [0xdc508000]
  let op ← take
  let dst := op / 2^24
  need (dst ≥ 2 && op == 0x007f0000 + dst*2^24 + lo) "unexpected load operands"
  return dst

private structure Loads where
  first : Nat
  second : Option Nat
  peak : Nat

/-- The second address may be prepared before the first. In either
schedule the first result must leave v[2:3] free for the second load.
Both pending results stay live until their waits. -/
private def loads (two : Bool) : Parser Loads := do
  if !two then
    inputAddress 0 2
    let dst ← load 2
    return ⟨dst,none,max 4 (dst+1)⟩
  let parallel := (← peek) == 0x7e060203
  if parallel then inputAddress 2 2
  let lo := if parallel then 4 else 2
  inputAddress 0 lo
  let x ← load lo
  need (x ≥ 4) "first load aliases second address"
  if !parallel then inputAddress 2 2
  let y ← load 2
  need (x != y) "second load overwrites pending first load"
  return ⟨x,some y,max (lo+2) (max x y + 1)⟩

private def outputAddress (base high : Nat) : Parser Unit :=
  words "output address carry pair" [0x32000000 + base,0x38020300 + high]

private structure Value where
  tree : Alu
  size : Nat

private structure File where
  live : List (Nat × Value)
  high : Nat
  reserved : List Nat -- delayed output carry and pending load destinations

private def File.get (r : File) (i : Nat) : Parser Value := do
  let some v := r.live.lookup i | reject s!"uninitialized or reserved v{i}"
  return v

private def File.set (r : File) (i : Nat) (v : Value) (width := 1) : Parser File := do
  need (i ≥ 2 && i+width ≤ 256) "write to an address or out-of-range register"
  -- MI200 ISA §3.6.4 requires even VGPR pairs. Address and shift pairs
  -- are fixed by the grammar. V_MAD_U64_U32 has a variable destination.
  need (i % width == 0) "unaligned VGPR pair"
  need (r.reserved.all fun k => k < i || k ≥ i + width) "overwrite of address or pending load"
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
  -- V_LSHL_ADD_U32 masks its second source to five bits, exactly
  -- like the native shl model. Do not accept operand modifiers.
  if w / 256 == 0xd1fd00 then
    let src ← take
    let a ← operand r (src%512) false
    let b ← operand r (src/512%512) false
    need (src / 2^27 == 0) "unsupported v_lshl_add modifiers"
    let c ← operand r (src/2^18) false
    return ← r.set (w%256) (binary .add (binary .shl a b) c)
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
  -- VOPC writes VCC. Consume it immediately, without a second reader.
  let cmp := w / 2^17
  let eq := cmp == 0x3eca
  let ne := cmp == 0x3ecd
  if cmp == 0x3ec9 || eq || ne then
    let a ← operand r x true
    let b ← r.get y
    let next ← take
    -- V_ADDC_CO_U32_e32 vD, vcc, 0, vB, vcc. The outgoing carry
    -- is dead. Every address carry chain starts with its own V_ADD_CO.
    if (eq || ne) && next / 2^25 == 28 then
      need (next%512 == 128) "expected zero addend in v_addc"
      let base ← r.get (next/512%256)
      return ← r.set (next/2^17%256)
        ⟨.incIf eq base.tree a.tree b.tree,base.size+a.size+b.size+2⟩
    need (next/256 == 0xd10000) "expected v_cndmask producing a flag"
    words "zero, one and VCC" [0x01a90280]
    let op := if eq then Op.eq else if ne then Op.ne else Op.lt
    return ← r.set (next%256) (binary op a b)
  if cmp == 0x3ecc then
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
  if w / 2^25 == 14 || w / 2^25 == 15 then
    -- Expanding min/max to a comparison and a select doubles the operands.
    return ← r.set dst ⟨.extreme (w / 2^25 == 15) a.tree b.tree, 2*(a.size+b.size)+2⟩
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
  let args ← loads two
  let temp ← take
  let high := temp / 2^17 % 256
  need (high ≥ 2 && temp == 0x7e000201 + high*2^17 + base) "unexpected address temporary"
  need (high != args.first && args.second != some high) "address aliases pending load"
  let early := (← peek) == 0x32000000 + base
  if early then outputAddress base high
  let mut r : File := ⟨[(args.first,⟨.arg 0,1⟩)],max args.peak (high+1),
    if early then [] else [high]⟩
  -- MI200 ISA pp. 30–31, VM_CNT. The two global dword reads retire in
  -- issue order. vmcnt(1) makes *only* the first input available and
  -- the second destination may not be overwritten, even by a high word.
  if (← peek) == 0xbf8c0f71 then
    let some y := args.second | reject "partial wait requires two loads"
    let _ ← take
    let ready ← vector {r with reserved := y :: r.reserved} (← take)
    r := {ready with reserved := r.reserved}
  words "s_waitcnt vmcnt(0)" [0xbf8c0f70]
  if let some y := args.second then
    r := {r with live := (y,⟨.arg 1,1⟩) :: r.live}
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

end Lorenz.Gpu.Native
