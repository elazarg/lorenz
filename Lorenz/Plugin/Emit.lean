import Lorenz.Plugin.Packing
import Lorenz.Plugin.Ports
import Lorenz.Plugin.Saves
import Lorenz.Wasm.Encode

/-!
# Emit admission gates, one bounded pass and ordered publication calls

The input regions and scratch space share one non-growing memory. Loop
cursors are reset on every entry. The independent reader checks the
instructions against the plan.
-/
namespace Lorenz.Plugin.Emit
open Wasm

def localSet (out : ByteArray) (i : Nat) := putNat (out.push 0x21) i
private def localTee (out : ByteArray) (i : Nat) := putNat (out.push 0x22) i
def getLocal (out : ByteArray) (i : Nat) := (Expr.get i).encode out
def lit (out : ByteArray) (n : Nat) := (Expr.const (BitVec.ofNat 32 n)).encode out
private def inc (out : ByteArray) (i : Nat) :=
  localSet ((lit (getLocal out i) 1).push 0x6a) i

/-- The word shift discards the two high index bits. Mask them explicitly
for a byte access so the same index selects the same element. -/
private def address (width : Element) (out : ByteArray) (i : Nat) :=
  let index := getLocal out i
  match width with
  | .word => (lit index 2).push 0x74
  | .byte => (lit index 1073741823).push 0x71

/-- The offset is already in bytes, including any alignment gap before scratch. -/
private def memoryOp (width : Element) (out : ByteArray) (op32 op8 : UInt8) (offset : Nat) :=
  let op := match width with
    | .word => (out.push op32).push 2
    | .byte => (out.push op8).push 0
  putNat op offset

private def loadAt (width : Element) (out : ByteArray) (cur offset i : Nat) :=
  localSet (memoryOp width (address width out cur) 0x28 0x2d offset) i

private def loadWord (k : Packing) (p : Plan) (out : ByteArray) (cur reader i : Nat) :=
  loadAt k.input out cur (k.offset (p.base reader)) i

private def storeScratch (k : Packing) (p : Plan) (out : ByteArray) (cur : Nat) (value : Expr) :=
  memoryOp k.output (value.encode (address k.output out cur)) 0x36 0x3a (k.scratch p)

private def setMin (out : ByteArray) (i : Nat) (a b : Expr) :=
  localSet ((Expr.select a b (.bin .lt a b)).encode out) i

private def clearCursor (out : ByteArray) (i : Nat) := localSet (lit out 0) i

/-- A countdown starts directly at the capped value. Its private cursor
survives writes to the visible binding in the body. -/
private def startLoop (out : ByteArray) (cur : Nat) : Traversal → ByteArray
  | .down n i => setMin out cur (.const (BitVec.ofNat 32 n)) (.get i)
  | .zip r s .. =>
    setMin (clearCursor out cur) (cur+1) (.get (lenSlot r)) (.get (lenSlot s))
  | .merge .. => clearCursor (clearCursor out cur) (cur+1)
  | .each .. | .times .. => clearCursor out cur

private def exhausted (cur reader : Nat) : Expr :=
  .bin .ge (.get cur) (.get (lenSlot reader))

private def finished (cur : Nat) : Traversal → Expr
  | .each r _ => exhausted cur r
  | .zip .. => .bin .ge (.get cur) (.get (cur+1))
  | .merge a b .. => .bin .band (exhausted cur a) (exhausted (cur+1) b)
  | .times n => .bin .ge (.get cur) (.const (BitVec.ofNat 32 n))
  | .down .. => .eqz (.get cur)

private def ifAvailable (out : ByteArray) (cur reader : Nat) :=
  getLocal (getLocal out cur) (lenSlot reader) ++ ByteArray.mk #[0x49,0x04,0x7f]

private def takeHead (out : ByteArray) (cur item : Nat) :=
  inc (localSet (getLocal out (cur+2)) item) cur

/-- Each merge cursor has a corresponding head two locals above it.
Only compare when both heads exist. A nonzero result takes the left
head, and only the chosen cursor advances. -/
private def advance (k : Packing) (p : Plan) (out : ByteArray) (cur : Nat) : Traversal → ByteArray
  | .each r i => loadWord k p out cur r i
  | .zip a b x y => loadWord k p (loadWord k p out cur a x) cur b y
  | .times _ => out
  | .down _ i =>
    let dec := (lit (getLocal out cur) 1).push 0x6b
    localSet (localTee dec cur) i
  | .merge a b x y prefer item =>
    let left := loadWord k p (ifAvailable out cur a) cur a (cur+2)
    let both := loadWord k p (ifAvailable left (cur+1) b) (cur+1) b (cur+3)
    let compared := (heads cur x y prefer).encode both
    let onlyLeft := (lit (compared.push 0x05) 1).push 0x0b
    let right := loadWord k p (onlyLeft.push 0x05) (cur+1) b (cur+3)
    let choice := (lit right 0).push 0x0b
    let yes := takeHead (choice ++ ByteArray.mk #[0x04,0x40]) cur item
    (takeHead (yes.push 0x05) (cur+1) item).push 0x0b

/-- A loop's exit label lies immediately outside its back edge label.
Every enclosing conditional within the loop adds one to its index. -/
private def body (k : Packing) (p : Plan) (exit : Nat) : Code → Nat → ByteArray → ByteArray
  | .skip, _, out => out
  | .stop, _, out => putNat (out.push 0x0c) exit
  | .set i e, _, out => localSet (e.encode out) i
  | .emit e, _, out => inc (storeScratch k p out p.slots e) p.slots
  | .update index old value hit, cur, out =>
    -- Check mark ≤ index < count before either memory access or the replacement expression.
    let saved := localTee (index.encode out) cur
    let lower := (getLocal saved (p.slots+1)).push 0x4f
    let inside := getLocal (getLocal lower cur) p.slots ++ ByteArray.mk #[0x49,0x71,0x04,0x40]
    let loaded := loadAt k.output inside cur (k.scratch p) old
    let stored := value.elim loaded (storeScratch k p loaded cur)
    let yes := localSet (lit stored 1) hit
    (localSet (lit (yes.push 0x05) 0) hit).push 0x0b
  | .finish e, _, out =>
    let start := ((e.encode out).push 0x04).push 0x40
    let saved := localSet (getLocal start p.slots) (p.slots+1)
    let restored := localSet (getLocal (saved.push 0x05) (p.slots+1)) p.slots
    restored.push 0x0b
  | .seq a b, cur, out => body k p exit b cur (body k p exit a cur out)
  | .branch test yes no, cur, out =>
    let start := ((test.encode out).push 0x04).push 0x40
    let other := (body k p (exit+1) yes cur start).push 0x05
    (body k p (exit+1) no cur other).push 0x0b
  | .probe reader i index yes no, cur, out =>
    -- Compare the unsigned word before converting it to a byte address.
    let saved := localTee (index.encode out) cur
    let test := getLocal saved (lenSlot reader) ++ ByteArray.mk #[0x49,0x04,0x40]
    let hit := loadWord k p test cur reader i
    let other := (body k p (exit+1) yes cur hit).push 0x05
    (body k p (exit+1) no cur other).push 0x0b
  | .loop t b, cur, out =>
    let start := startLoop out cur t ++ ByteArray.mk #[0x02,0x40,0x03,0x40]
    let test := (finished cur t).encode start ++ ByteArray.mk #[0x0d,1]
    let visit := body k p 1 b (cur+t.temps) (advance k p test cur t)
    let back := match t with
      | .merge .. | .down .. => visit
      | _ => inc visit cur
    back ++ ByteArray.mk #[0x0c,0,0x0b,0x0b]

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

private def save : List Expr → Nat → ByteArray → ByteArray
  | [], _, out => out
  | e :: rest, slot, out => save rest (slot+1) (localSet (e.encode out) slot)

def gates (p : Plan) (saves : Batches := {}) :=
  let maxTest := (lit (getLocal (prelude p) p.top) p.limit).push 0x4b
  let failed := p.caps.zipIdx.foldl (fun out (cap, i) =>
    lit (getLocal out (lenSlot i)) cap ++ ByteArray.mk #[0x4b,0x72]) maxTest
  let input := exitIf failed 0
  let prices := save saves.early p.arity input
  let steps := exitIf ((p.steps.encode (getLocal prices 1)).push 0x49) 0
  let room := save saves.late (p.arity+saves.early.length) steps
  let cells := exitIf ((p.cells.encode (getLocal room 2)).push 0x49) 0
  exitIf ((getLocal cells 3).push 0x45) 0

private def runBodyWith (k : Packing) (p : Plan) (out : ByteArray) :=
  body k p 0 p.body p.first out

def runBody (p : Plan) (out : ByteArray) := runBodyWith .words p out

private def offer (k : Packing) (p : Plan) (out : ByteArray) (index : Nat) :=
  let args := getLocal (lit out (k.scratch p)) p.slots
  exitIf (putNat (args.push 0x10) index) 4

/-- Each rejection advances to the next import if the original call grant
covers that attempt. Every attempt sees the same pointer and length. -/
def settlePorts (ports : Ports) (k : Packing) (p : Plan) (out : ByteArray) : ByteArray := Id.run do
  let valid := exitIf ((getLocal out p.result).push 0x45) 1
  let funded := exitIf ((getLocal valid 4).push 0x45) 2
  let mut reply := offer k p funded 0
  for j in [1:ports.count] do
    let short := (lit (getLocal reply 4) (j+1)).push 0x49
    reply := offer k p (exitIf short 2) j
  return lit reply 3 ++ ByteArray.mk #[0x0f,0x0b]

def settle (p : Plan) (out : ByteArray) := settlePorts {} .words p out

private def sized (out payload : ByteArray) := putNat out payload.size ++ payload
private def putSection (out : ByteArray) (id : UInt8) (bs : ByteArray) := sized (out.push id) bs

private def types (out : ByteArray) (n : Nat) :=
  putNat out n ++ (List.replicate n 0x7f).toByteArray

structure Definition where
  arity : Nat
  results : Nat
  code : ByteArray

private def signature (out : ByteArray) (arity results : Nat) :=
  types (types (out.push 0x60) arity) results

private def host (out : ByteArray) (name : String) (typeIndex : Nat) :=
  putNat ((sized (sized out "lorenz".toUTF8) name.toUTF8).push 0) typeIndex

/-- Publication imports share type zero. An optional lookup follows
them with type one, returning a value and a presence flag. Function
and type indices for definitions start after their respective imports. -/
def assembleImports (ports : Ports) (lookup : Option String) (k : Packing) (p : Plan)
    (entry : ByteArray) (helpers : List Definition) (scratch : Option Nat) : ByteArray :=
  let defs := ⟨p.arity,1,entry⟩ :: helpers
  let start := ByteArray.mk #[0,0x61,0x73,0x6d,1,0,0,0]
  let hostTypes := 1 + lookup.isSome.toNat
  let hostCount := ports.count + lookup.isSome.toNat
  let pubs := signature (putNat .empty (defs.length + hostTypes)) 2 1
  let sigs := if lookup.isSome then signature pubs 1 2 else pubs
  let signatures := defs.foldl (fun out f => signature out f.arity f.results) sigs
  let hosts := ports.names.foldl (fun out port => host out port 0) (putNat .empty hostCount)
  let hosts := match lookup with
    | some name => host hosts name 1
    | none => hosts
  let imports := putSection (putSection start 1 signatures) 2 hosts
  let count := putNat .empty defs.length
  let fn := putSection imports 3 ((List.range' hostTypes defs.length).foldl putNat count)
  let pages := k.pages p
  let mem := putSection fn 5 (putNat (putNat (ByteArray.mk #[1,1]) pages) pages)
  let globals := match scratch with
    | none => mem
    | some offset => putSection mem 6 ((lit (ByteArray.mk #[1,0x7f,0]) offset).push 0x0b)
  let n := putNat .empty (if scratch.isSome then 3 else 2)
  let run := putNat ((sized n (k.exportName p).toUTF8).push 0) hostCount
  let exports := sized run "memory".toUTF8 ++ ByteArray.mk #[2,0]
  let names := if scratch.isSome then sized exports "scratch".toUTF8 ++ ByteArray.mk #[3,0] else exports
  putSection (putSection globals 7 names) 10 (defs.foldl (fun out f => sized out f.code) count)

def assemblePorts (ports : Ports) (k : Packing) (p : Plan) (entry : ByteArray)
    (helpers : List Definition) (scratch : Option Nat) : ByteArray :=
  assembleImports ports none k p entry helpers scratch

def assemble (p : Plan) (entry : ByteArray) (helpers : List Definition)
    (scratch : Option Nat) : ByteArray :=
  assemblePorts {} .words p entry helpers scratch

/-- The single-pass ABI has no private helpers or scratch global. -/
def modulePorts (ports : Ports) (k : Packing) (p : Plan) : ByteArray :=
  let entry := settlePorts ports k p (runBodyWith k p (gates p))
  assemblePorts ports k p entry [] none

def moduleWith (k : Packing) (p : Plan) : ByteArray := modulePorts {} k p

def module (p : Plan) : ByteArray := moduleWith .words p

end Lorenz.Plugin.Emit
