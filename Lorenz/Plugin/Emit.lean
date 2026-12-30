import Lorenz.Plugin.Plan
import Lorenz.Wasm.Encode

/-!
# Emit admission gates, one bounded pass and a terminal host call

The input regions and scratch space share one non-growing memory. A scan's
cursor is reset on every entry. The independent reader checks the
instructions against the plan.
-/
namespace Lorenz.Plugin.Emit
open Wasm

private def localSet (out : ByteArray) (i : Nat) := putNat (out.push 0x21) i
private def getLocal (out : ByteArray) (i : Nat) := (Expr.get i).encode out
private def lit (out : ByteArray) (n : Nat) := (Expr.const (BitVec.ofNat 32 n)).encode out
private def inc (out : ByteArray) (i : Nat) :=
  localSet ((lit (getLocal out i) 1).push 0x6a) i
private def address (out : ByteArray) (i : Nat) := (lit (getLocal out i) 2).push 0x74

private def loadWord (p : Plan) (out : ByteArray) (cur reader i : Nat) :=
  let read := putNat (address out cur ++ ByteArray.mk #[0x28,2]) (4 * p.base reader)
  localSet read i

/-- A scan's exit label lies immediately outside its loop label.
Every enclosing conditional within the scan adds one to its index. -/
private def body (p : Plan) (exit : Nat) : Code → Nat → ByteArray → ByteArray
  | .skip, _, out => out
  | .stop, _, out => putNat (out.push 0x0c) exit
  | .set i e, _, out => localSet (e.encode out) i
  | .emit e, _, out =>
    let push := e.encode (address out p.slots)
    let store := putNat ((push.push 0x36).push 2) (4 * p.scratch)
    inc store p.slots
  | .finish e, _, out =>
    let start := ((e.encode out).push 0x04).push 0x40
    let saved := localSet (getLocal start p.slots) (p.slots+1)
    let restored := localSet (getLocal (saved.push 0x05) (p.slots+1)) p.slots
    restored.push 0x0b
  | .seq a b, cur, out => body p exit b cur (body p exit a cur out)
  | .branch test yes no, cur, out =>
    let start := ((test.encode out).push 0x04).push 0x40
    let other := (body p (exit+1) yes cur start).push 0x05
    (body p (exit+1) no cur other).push 0x0b
  | .probe reader i index yes no, cur, out =>
    -- Compare the unsigned word before shifting it to a byte address.
    let saved := putNat ((index.encode out).push 0x22) cur
    let test := getLocal saved (lenSlot reader) ++ ByteArray.mk #[0x49,0x04,0x40]
    let hit := loadWord p test cur reader i
    let other := (body p (exit+1) yes cur hit).push 0x05
    (body p (exit+1) no cur other).push 0x0b
  | .scan reader i b, cur, out =>
    let init := localSet (lit out 0) cur
    let start := init ++ ByteArray.mk #[0x02,0x40,0x03,0x40]
    let test := getLocal (getLocal start cur) (lenSlot reader) ++ ByteArray.mk #[0x4f,0x0d,1]
    let visit := body p 1 b (cur+1) (loadWord p test cur reader i)
    inc visit cur ++ ByteArray.mk #[0x0c,0,0x0b,0x0b]

private def exitIf (out : ByteArray) (status : Nat) :=
  lit (out ++ ByteArray.mk #[0x04,0x40]) status ++ ByteArray.mk #[0x0f,0x0b]

/-- One read and one write initialize the maximum. Each comparison
executes exactly one arm, so every additional reader costs six operations. -/
private def longest (p : Plan) (out : ByteArray) : ByteArray := Id.run do
  if p.readers ≤ 1 then return out
  let slot := p.top
  let mut code := localSet (getLocal out 0) slot
  let top := Expr.get slot
  for i in [1:p.readers] do
    let next := Expr.get (lenSlot i)
    let larger := Expr.branch (.bin .lt top next) next top
    code := localSet (larger.encode code) slot
  return code

private def function (p : Plan) :=
  let locals := (putNat (ByteArray.mk #[1]) (p.locals - p.arity)).push 0x7f
  let input := exitIf ((lit (getLocal (longest p locals) p.top) p.limit).push 0x4b) 0
  let steps := exitIf ((p.steps.encode (getLocal input 1)).push 0x49) 0
  let cells := exitIf ((p.cells.encode (getLocal steps 2)).push 0x49) 0
  let frames := exitIf ((getLocal cells 3).push 0x45) 0
  let pass := body p 0 p.body p.first frames
  let valid := exitIf ((getLocal pass p.result).push 0x45) 1
  let funded := exitIf ((getLocal valid 4).push 0x45) 2
  let args := getLocal (lit funded (4 * p.scratch)) p.slots
  let reply := exitIf (args ++ ByteArray.mk #[0x10,0]) 4
  lit reply 3 ++ ByteArray.mk #[0x0f,0x0b]

private def sized (out payload : ByteArray) := putNat out payload.size ++ payload
private def putSection (out : ByteArray) (id : UInt8) (bs : ByteArray) := sized (out.push id) bs

def module (p : Plan) : ByteArray :=
  let start := ByteArray.mk #[0,0x61,0x73,0x6d,1,0,0,0]
  let signatures := putNat (ByteArray.mk #[2,0x60,2,0x7f,0x7f,1,0x7f,0x60]) p.arity ++
    (List.replicate p.arity 0x7f).toByteArray ++ ByteArray.mk #[1,0x7f]
  let host := sized (sized (ByteArray.mk #[1]) "lorenz".toUTF8) "publish".toUTF8
  let imports := putSection (putSection start 1 signatures) 2 (host ++ ByteArray.mk #[0,0])
  let fn := putSection imports 3 (ByteArray.mk #[1,1])
  let mem := putSection fn 5 (putNat (putNat (ByteArray.mk #[1,1]) p.pages) p.pages)
  let entry := sized (ByteArray.mk #[2]) p.exportName.toUTF8 ++ ByteArray.mk #[0,1]
  let exports := putSection mem 7 (sized entry "memory".toUTF8 ++ ByteArray.mk #[2,0])
  putSection exports 10 (sized (ByteArray.mk #[1]) (function p))

end Lorenz.Plugin.Emit
