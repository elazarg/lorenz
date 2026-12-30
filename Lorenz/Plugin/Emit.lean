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

def localSet (out : ByteArray) (i : Nat) := putNat (out.push 0x21) i
def getLocal (out : ByteArray) (i : Nat) := (Expr.get i).encode out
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

def exitIf (out : ByteArray) (status : Nat) :=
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

/-- One i32 local group and the maximum length, shared by entries and private passes. -/
def prelude (p : Plan) :=
  let locals := (putNat (ByteArray.mk #[1]) (p.locals - p.arity)).push 0x7f
  longest p locals

def gates (p : Plan) :=
  let input := exitIf ((lit (getLocal (prelude p) p.top) p.limit).push 0x4b) 0
  let steps := exitIf ((p.steps.encode (getLocal input 1)).push 0x49) 0
  let cells := exitIf ((p.cells.encode (getLocal steps 2)).push 0x49) 0
  exitIf ((getLocal cells 3).push 0x45) 0

def runBody (p : Plan) (out : ByteArray) := body p 0 p.body p.first out

def settle (p : Plan) (out : ByteArray) :=
  let valid := exitIf ((getLocal out p.result).push 0x45) 1
  let funded := exitIf ((getLocal valid 4).push 0x45) 2
  let args := getLocal (lit funded (4 * p.scratch)) p.slots
  let reply := exitIf (args ++ ByteArray.mk #[0x10,0]) 4
  lit reply 3 ++ ByteArray.mk #[0x0f,0x0b]

private def sized (out payload : ByteArray) := putNat out payload.size ++ payload
private def putSection (out : ByteArray) (id : UInt8) (bs : ByteArray) := sized (out.push id) bs

private def types (out : ByteArray) (n : Nat) :=
  putNat out n ++ (List.replicate n 0x7f).toByteArray

structure Definition where
  arity : Nat
  results : Nat
  code : ByteArray

/-- Function zero imports publication. Each definition gets its own type
at the same index. Only function one is exported. When present, the immutable
scratch global gives the byte offset of the final publication buffer. -/
def assemble (p : Plan) (entry : ByteArray) (helpers : List Definition)
    (scratch : Option Nat) : ByteArray :=
  let defs := ⟨p.arity,1,entry⟩ :: helpers
  let start := ByteArray.mk #[0,0x61,0x73,0x6d,1,0,0,0]
  let hostType := putNat .empty (defs.length + 1) ++ ByteArray.mk #[0x60,2,0x7f,0x7f,1,0x7f]
  let signatures := defs.foldl (fun out f => types (types (out.push 0x60) f.arity) f.results) hostType
  let host := sized (sized (ByteArray.mk #[1]) "lorenz".toUTF8) "publish".toUTF8
  let imports := putSection (putSection start 1 signatures) 2 (host ++ ByteArray.mk #[0,0])
  let count := putNat .empty defs.length
  let fn := putSection imports 3 ((List.range' 1 defs.length).foldl putNat count)
  let mem := putSection fn 5 (putNat (putNat (ByteArray.mk #[1,1]) p.pages) p.pages)
  let globals := match scratch with
    | none => mem
    | some offset => putSection mem 6 ((lit (ByteArray.mk #[1,0x7f,0]) offset).push 0x0b)
  let n := putNat .empty (if scratch.isSome then 3 else 2)
  let run := sized n p.exportName.toUTF8 ++ ByteArray.mk #[0,1]
  let exports := sized run "memory".toUTF8 ++ ByteArray.mk #[2,0]
  let names := if scratch.isSome then sized exports "scratch".toUTF8 ++ ByteArray.mk #[3,0] else exports
  putSection (putSection globals 7 names) 10 (defs.foldl (fun out f => sized out f.code) count)

def module (p : Plan) : ByteArray :=
  assemble p (settle p (runBody p (gates p))) [] none

end Lorenz.Plugin.Emit
