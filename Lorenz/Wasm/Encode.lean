import Lorenz.Wasm.Function

/-!
# WebAssembly binary encoding

Single i32 function, fixed signature, no imports. A pool exports its
fixed-size memory as `memory`. The only data segment starts at zero.
See WebAssembly Core 1, chapter 5. This encoder is outside the validation path.
-/
namespace Lorenz.Wasm

private def opcode : Bin → UInt8
  | .eq => 0x46  | .ne => 0x47  | .lt => 0x49  | .gt => 0x4b
  | .le => 0x4d  | .ge => 0x4f  | .add => 0x6a | .sub => 0x6b
  | .mul => 0x6c | .div => 0x6e | .rem => 0x70 | .band => 0x71
  | .bor => 0x72 | .xor => 0x73 | .shl => 0x74 | .shr => 0x76

/-- Unsigned LEB128, also used for unbounded naturals in receipts. -/
def putNat (out : ByteArray) (n : Nat) : ByteArray :=
  if n < 128 then out.push n.toUInt8
  else putNat (out.push (n.toUInt8 ||| 128)) (n / 128)
termination_by n
decreasing_by omega

/-- Signed LEB128. The last byte carries the sign in bit 6. -/
private def putSigned (out : ByteArray) (w : Word) : ByteArray := Id.run do
  let mut buf := out
  let mut n := w.toInt
  for _ in [:5] do
    let b := (n % 128).toNat.toUInt8
    if -64 ≤ n && n < 64 then return buf.push b
    buf := buf.push (b ||| 128)
    n := n / 128
  return buf

def Expr.encode (out : ByteArray) : Expr → ByteArray
  | .const w => putSigned (out.push 0x41) w
  | .get i => putNat (out.push 0x20) i
  | .eqz x => (x.encode out).push 0x45
  | .bin op x y => (y.encode (x.encode out)).push (opcode op)
  | .select x y c => (c.encode (y.encode (x.encode out))).push 0x1b
  | .branch c x y =>
    let beginIf := ((c.encode out).push 0x04).push 0x7f
    (y.encode ((x.encode beginIf).push 0x05)).push 0x0b

private def instructions (out : ByteArray) (slot : Nat) : Body → ByteArray
  | .ret e => ((e.encode out).push 0x0f).push 0x0b
  | .save e rest => instructions (putNat ((e.encode out).push 0x21) slot) (slot+1) rest
  | .update i e rest => instructions (putNat ((e.encode out).push 0x21) i) slot rest

private def sized (out payload : ByteArray) : ByteArray :=
  putNat out payload.size ++ payload

private def putSection (out : ByteArray) (id : UInt8) (content : ByteArray) :=
  sized (out.push id) content

def Module.encode (m : Module) : ByteArray := Id.run do
  let mut buf := ByteArray.mk #[0x00,0x61,0x73,0x6d,0x01,0x00,0x00,0x00]
  let signature := putNat (ByteArray.mk #[1,0x60]) m.arity ++
    (List.replicate m.arity 0x7f).toByteArray ++ ByteArray.mk #[1,0x7f]
  buf := putSection buf 1 signature
  buf := putSection buf 3 (ByteArray.mk #[1,0])
  let run := ByteArray.mk #[3,0x72,0x75,0x6e,0,0]
  if m.image.isEmpty then
    buf := putSection buf 7 (ByteArray.mk #[1] ++ run)
  else
    buf := putSection buf 5 (putNat (putNat (ByteArray.mk #[1,1]) m.pages) m.pages)
    let mem := ByteArray.mk #[6,0x6d,0x65,0x6d,0x6f,0x72,0x79,2,0]
    buf := putSection buf 7 (ByteArray.mk #[2] ++ run ++ mem)
  let count := m.body.locals
  let locals := if count = 0 then ByteArray.mk #[0]
    else (putNat (ByteArray.mk #[1]) count).push 0x7f
  let fn := instructions locals m.arity m.body
  buf := putSection buf 10 (sized (ByteArray.mk #[1]) fn)
  unless m.image.isEmpty do
    buf := putSection buf 11 (sized (ByteArray.mk #[1,0,0x41,0,0x0b]) m.image)
  return buf

end Lorenz.Wasm
