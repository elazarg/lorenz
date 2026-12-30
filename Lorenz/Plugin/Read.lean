import Lorenz.Plugin.Packing
import Lorenz.Plugin.Ports
import Lorenz.Plugin.Saves
import Lorenz.Wasm.Decode
import Lorenz.Plugin.DirectPlan

/-!
# Checking an open WebAssembly module against a plan

The plan fixes the shape of every block and expression. Parse the operands
from the submitted module so valid padded integer encodings remain legal.
Section lengths refer to the bytes actually consumed, including padding.
-/
namespace Lorenz.Plugin
open Wasm.Read

namespace Binary

private def sized (body : Parser Unit) : Parser Unit := do
  let size ← unsigned
  let r ← get
  let stop := r.pos + size
  need (stop ≤ r.bytes.size) "truncated section or function body"
  body
  need ((← get).pos == stop) "incorrect section or function body size"

def count (expected : Nat) : Parser Unit := do
  let n ← unsigned
  if n != expected then reject s!"expected {expected}, found {n}"

private def name (expected : String) : Parser Unit := do
  let bytes := expected.toUTF8
  count bytes.size
  need ((← slice bytes.size) == bytes) s!"expected name '{expected}'"

private def signature (arity results : Nat) : Parser Unit := do
  tag 0x60
  count arity
  for _ in [:arity] do tag 0x7f
  count results
  for _ in [:results] do tag 0x7f

private def binary : Parser Wasm.Bin := do
  match ← byte with
  | 0x46 => return .eq  | 0x47 => return .ne  | 0x49 => return .lt  | 0x4b => return .gt
  | 0x4d => return .le  | 0x4f => return .ge  | 0x6a => return .add | 0x6b => return .sub
  | 0x6c => return .mul | 0x6e => return .div | 0x70 => return .rem | 0x71 => return .band
  | 0x72 => return .bor | 0x73 => return .xor | 0x74 => return .shl | 0x76 => return .shr
  | _ => reject "expected an i32 binary instruction"

def constant (n : Nat) : Parser Unit := do
  tag 0x41
  need ((← signed).toNat == n) "incorrect i32 constant"

def localGet (i : Nat) : Parser Unit := do tag 0x20; count i
def localSet (i : Nat) : Parser Unit := do tag 0x21; count i
private def localTee (i : Nat) : Parser Unit := do tag 0x22; count i

private def expression : Wasm.Expr → Parser Unit
  | .const w => constant w.toNat
  | .get i => localGet i
  | .eqz a => do expression a; tag 0x45
  | .bin op a b => do
    expression a
    expression b
    need ((← binary) == op) "wrong i32 binary instruction"
  | .select a b t => do expression a; expression b; expression t; tag 0x1b
  | .branch t y n => do
    expression t
    literal [0x04,0x7f]
    expression y
    tag 0x05
    expression n
    tag 0x0b

private def address (width : Element) (i : Nat) : Parser Unit := do
  localGet i
  match width with
  | .word => constant 2; tag 0x74
  | .byte => constant 1073741823; tag 0x71

/-- Decode both immediates as unsigned integers, including valid padding.
The access width fixes the opcode and natural alignment together.
The caller supplies the expected byte offset for the selected region. -/
private def memoryOp (width : Element) (op32 op8 : UInt8) (offset : Nat) : Parser Unit := do
  match width with
  | .word => tag op32; count 2
  | .byte => tag op8; count 0
  count offset

private def loadAt (width : Element) (cursor offset i : Nat) : Parser Unit := do
  address width cursor
  memoryOp width 0x28 0x2d offset
  localSet i

private def loadWord (k : Packing) (p : Plan) (cursor reader i : Nat) : Parser Unit :=
  loadAt k.input cursor (k.offset (p.base reader)) i

private def storeScratch (k : Packing) (p : Plan) (cursor : Nat) (value : Wasm.Expr) :
    Parser Unit := do
  address k.output cursor
  expression value
  memoryOp k.output 0x36 0x3a (k.scratch p)

private def increment (i : Nat) : Parser Unit := do
  localGet i
  constant 1
  tag 0x6a
  localSet i

/-- Check both operands of the unsigned minimum again at the comparison.
Only an ascending loop initializes the first cursor to zero. -/
private def startLoop (cursor : Nat) (t : Traversal) : Parser Unit := do
  if let .down n i := t then
    constant n
    localGet i
    constant n
    localGet i
    literal [0x49,0x1b]
    localSet cursor
    return
  constant 0
  localSet cursor
  match t with
  | .zip r s .. =>
    localGet (lenSlot r)
    localGet (lenSlot s)
    localGet (lenSlot r)
    localGet (lenSlot s)
    literal [0x49,0x1b]
    localSet (cursor+1)
  | .merge .. =>
    constant 0
    localSet (cursor+1)
  | _ => pure ()

private def exhausted (cursor reader : Nat) : Parser Unit := do
  localGet cursor
  localGet (lenSlot reader)
  tag 0x4f

private def finished (cursor : Nat) : Traversal → Parser Unit
  | .each r _ => exhausted cursor r
  | .zip .. => do
    localGet cursor
    localGet (cursor+1)
    tag 0x4f
  | .merge a b .. => do
    exhausted cursor a
    exhausted (cursor+1) b
    tag 0x71
  | .times n => do
    localGet cursor
    constant n
    tag 0x4f
  | .down .. => do
    localGet cursor
    tag 0x45

private def ifAvailable (cursor reader : Nat) : Parser Unit := do
  localGet cursor
  localGet (lenSlot reader)
  literal [0x49,0x04,0x7f]

private def takeHead (cursor item : Nat) : Parser Unit := do
  localGet (cursor+2)
  localSet item
  increment cursor

/-- Both loads of the right head must use its own cursor and region.
Only the arm with both heads available may evaluate the comparison. -/
private def advance (k : Packing) (p : Plan) (cursor : Nat) : Traversal → Parser Unit
  | .each r i => loadWord k p cursor r i
  | .zip a b x y => do
    loadWord k p cursor a x
    loadWord k p cursor b y
  | .times _ => pure ()
  | .down _ i => do
    localGet cursor
    constant 1
    tag 0x6b
    localTee cursor
    localSet i
  | .merge a b x y prefer item => do
    ifAvailable cursor a
    loadWord k p cursor a (cursor+2)
    ifAvailable (cursor+1) b
    loadWord k p (cursor+1) b (cursor+3)
    expression (heads cursor x y prefer)
    tag 0x05
    constant 1
    literal [0x0b,0x05]
    loadWord k p (cursor+1) b (cursor+3)
    constant 0
    literal [0x0b,0x04,0x40]
    takeHead cursor item
    tag 0x05
    takeHead (cursor+1) item
    tag 0x0b

private def commands (k : Packing) (p : Plan) (cursor exit : Nat) : Code → Parser Unit
  | .skip => pure ()
  | .stop => do
    need (p.first < cursor) "branch outside a plugin loop"
    tag 0x0c
    count exit
  | .set i e => do expression e; localSet i
  | .emit e => do
    storeScratch k p p.slots e
    increment p.slots
  | .update index old value hit => do
    expression index
    localTee cursor
    localGet (p.slots+1)
    tag 0x4f
    localGet cursor
    localGet p.slots
    literal [0x49,0x71,0x04,0x40]
    loadAt k.output cursor (k.scratch p) old
    if let some v := value then storeScratch k p cursor v
    constant 1
    localSet hit
    tag 0x05
    constant 0
    localSet hit
    tag 0x0b
  | .finish e => do
    expression e
    literal [0x04,0x40]
    localGet p.slots
    localSet (p.slots+1)
    tag 0x05
    localGet (p.slots+1)
    localSet p.slots
    tag 0x0b
  | .seq a b => do commands k p cursor exit a; commands k p cursor exit b
  | .branch t y n => do
    expression t
    literal [0x04,0x40]
    commands k p cursor (exit+1) y
    tag 0x05
    commands k p cursor (exit+1) n
    tag 0x0b
  | .probe reader i index y n => do
    expression index
    localTee cursor
    localGet (lenSlot reader)
    literal [0x49,0x04,0x40]
    loadWord k p cursor reader i
    commands k p cursor (exit+1) y
    tag 0x05
    commands k p cursor (exit+1) n
    tag 0x0b
  | .loop t b => do
    startLoop cursor t
    literal [0x02,0x40,0x03,0x40]
    finished cursor t
    tag 0x0d
    count 1
    advance k p cursor t
    commands k p (cursor+t.temps) 1 b
    match t with
    | .merge .. | .down .. => pure ()
    | _ => increment cursor
    tag 0x0c
    count 0
    literal [0x0b,0x0b]

def returnIf (status : Nat) : Parser Unit := do
  literal [0x04,0x40]
  constant status
  literal [0x0f,0x0b]

/-- Check the initial maximum and both possible values of each update. -/
private def longest (p : Plan) : Parser Unit := do
  if p.readers ≤ 1 then return
  let top := p.top
  localGet 0
  localSet top
  for i in [1:p.readers] do
    let next := lenSlot i
    localGet top
    localGet next
    literal [0x49,0x04,0x7f]
    localGet next
    tag 0x05
    localGet top
    tag 0x0b
    localSet top

def prelude (p : Plan) : Parser Unit := do
  count 1
  count (p.locals - p.arity)
  tag 0x7f
  longest p

private def save : List Wasm.Expr → Nat → Parser Unit
  | [], _ => pure ()
  | e :: rest, slot => do
    expression e
    localSet slot
    save rest (slot+1)

def gates (p : Plan) (saves : Batches := {}) : Parser Unit := do
  prelude p
  localGet p.top
  constant p.limit
  tag 0x4b
  for (cap, i) in p.caps.zipIdx do
    localGet (lenSlot i)
    constant cap
    tag 0x4b
    tag 0x72
  returnIf 0
  save saves.early p.arity
  localGet 1
  expression p.steps
  tag 0x49
  returnIf 0
  save saves.late (p.arity+saves.early.length)
  localGet 2
  expression p.cells
  tag 0x49
  returnIf 0
  localGet 3
  tag 0x45
  returnIf 0

private def runBodyWith (k : Packing) (p : Plan) := commands k p p.first 0 p.body

def runBody (p : Plan) := runBodyWith .words p

/-- Only the first attempt uses the zero test. Check the unsigned quota
comparison, arguments and import index for each subsequent call. -/
def settlePorts (ports : Ports) (k : Packing) (p : Plan) : Parser Unit := do
  localGet p.result
  tag 0x45
  returnIf 1
  for j in [:ports.count] do
    localGet 4
    if j = 0 then tag 0x45
    else
      constant (j+1)
      tag 0x49
    returnIf 2
    constant (k.scratch p)
    localGet p.slots
    tag 0x10
    count j
    returnIf 4
  constant 3
  literal [0x0f,0x0b]

def settle (p : Plan) := settlePorts {} .words p

structure Definition where
  arity : Nat
  results : Nat
  code : Parser Unit

private def host (port : String) (typeIndex : Nat) : Parser Unit := do
  name "lorenz"
  name port
  tag 0
  count typeIndex

/-- The plan fixes every count, including the private functions, the
optional global and the export directory. Never loop on a submitted count. -/
private def module (ports : Ports) (lookup : Option String) (k : Packing) (p : Plan)
    (entry : Parser Unit) (helpers : List Definition) (scratch : Option Nat) : Parser Unit := do
  let defs := ⟨p.arity,1,entry⟩ :: helpers
  let hostTypes := 1 + lookup.isSome.toNat
  let hostCount := ports.count + lookup.isSome.toNat
  literal [0,97,115,109,1,0,0,0]
  tag 1
  sized do
    count (defs.length + hostTypes)
    signature 2 1
    if lookup.isSome then signature 1 2
    for f in defs do signature f.arity f.results
  tag 2
  sized do
    count hostCount
    for port in ports.names do host port 0
    if let some port := lookup then host port 1
  tag 3
  sized do
    count defs.length
    for i in [:defs.length] do count (i+hostTypes)
  tag 5
  sized do
    count 1
    tag 1
    count (k.pages p)
    count (k.pages p)
  if let some offset := scratch then
    tag 6
    sized do
      count 1
      literal [0x7f,0]
      constant offset
      tag 0x0b
  tag 7
  sized do
    count (if scratch.isSome then 3 else 2)
    name (k.exportName p)
    tag 0
    count hostCount
    name "memory"
    tag 2
    count 0
    if scratch.isSome then
      name "scratch"
      tag 3
      count 0
  tag 10
  sized do
    count defs.length
    for f in defs do sized f.code
  let r ← get
  need (r.pos == r.bytes.size) "trailing bytes"

def checkModuleImports (ports : Ports) (lookup : Option String) (k : Packing) (p : Plan)
    (entry : Parser Unit) (helpers : List Definition) (scratch : Option Nat)
    (bytes : ByteArray) : Except String Unit :=
  ((module ports lookup k p entry helpers scratch).run {bytes}).map Prod.fst

def checkModulePorts (ports : Ports) (k : Packing) (p : Plan) (entry : Parser Unit)
    (helpers : List Definition) (scratch : Option Nat) (bytes : ByteArray) : Except String Unit :=
  checkModuleImports ports none k p entry helpers scratch bytes

def checkModule (p : Plan) (entry : Parser Unit) (helpers : List Definition)
    (scratch : Option Nat) (bytes : ByteArray) : Except String Unit :=
  checkModulePorts {} .words p entry helpers scratch bytes

end Binary

/-- Check the entire binary against an independently supplied plan.
Then independently decode the admission prefix and, in the supported
word fragment, the whole instruction tree.
Plan well-formedness is a separate obligation of the caller. -/
def readPorts (ports : Ports) (k : Packing) (p : Plan) (bytes : ByteArray) : Except String Unit :=
  let entry := Binary.gates p *> Binary.runBodyWith k p *> Binary.settlePorts ports k p
  match Binary.checkModulePorts ports k p entry [] none bytes with
  | .error err => .error err
  | .ok () =>
    if GateCode.checked p bytes k ports then
      if DirectPlan.required ports k p → DirectPlan.Matches p bytes then .ok ()
      else .error "decoded WebAssembly instructions disagree with the full word plan"
    else .error "decoded WebAssembly instructions disagree with the admission plan"

theorem readPorts_gate {ports : Ports} {k : Packing} {p : Plan} {bytes : ByteArray}
    (ok : readPorts ports k p bytes = .ok ()) : GateCode.checked p bytes k ports := by
  unfold readPorts at ok
  dsimp only at ok
  split at ok
  · contradiction
  · split at ok <;> first | assumption | contradiction

theorem readPorts_direct {p : Plan} {bytes : ByteArray}
    (ok : readPorts {} .words p bytes = .ok ()) (good : DirectBody.supported p.body = true) :
    DirectPlan.Matches p bytes := by
  unfold readPorts at ok
  dsimp only at ok
  split at ok
  · contradiction
  · split at ok
    · split at ok
      · rename_i checked
        exact checked ⟨rfl,rfl,good⟩
      · contradiction
    · contradiction

def readWith (k : Packing) (p : Plan) (bytes : ByteArray) : Except String Unit :=
  readPorts {} k p bytes

def read (guide : Plan) (bytes : ByteArray) : Except String Unit :=
  readWith .words guide bytes

end Lorenz.Plugin
