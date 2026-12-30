import Lorenz.Wasm.Function

/-!
# A separate binary reader and validator

Read exactly the supported WebAssembly subset. Parse postfix instructions
with a stack of expressions per label. At an `else` or `end` the arm must
have produced exactly one i32. Locals are initialized in order before
their first read and may be reassigned between expression groups.
No encoder or optimization rules are imported here.
-/
namespace Lorenz.Wasm

def maxModuleBytes : Nat := 16 * 1024 * 1024
def maxCodeBytes : Nat := 256 * 1024
def maxLocals : Nat := 4096
/-- Bound the depth of the decoded body even when every write reuses a local. -/
def maxAssignments : Nat := 4096
def maxExprDepth : Nat := 512

namespace Read

/-- Kernel reduction walks the remaining list once. The equality ties
that suffix to the original array even for a cursor supplied by a caller.
Keep it lazy so the compiled reader below needs no list of bytes. -/
structure Cursor where
  bytes : ByteArray
  pos : Nat := 0
  unread : Unit → List UInt8 := fun _ => bytes.data.toList.drop pos
  agrees : unread () = bytes.data.toList.drop pos := by rfl

private def Cursor.next (r : Cursor) : Cursor where
  bytes := r.bytes
  pos := r.pos + 1
  unread := fun _ => (r.unread ()).drop 1
  agrees := by rw [r.agrees, List.drop_drop]

private theorem Cursor.next_eq (r : Cursor) :
    r.next = {bytes := r.bytes, pos := r.pos + 1} := by
  unfold next
  congr 1
  funext u
  rw [r.agrees, List.drop_drop]

abbrev Parser := StateT Cursor (Except String)

def reject (why : String) : Parser α := do
  throw s!"invalid Lorenz WebAssembly at byte {(← get).pos}: {why}"

def need (p : Bool) (msg : String) : Parser Unit := do
  unless p do reject msg

def byte : Parser UInt8 := do
  let r ← get
  match (r.unread ()).head? with
  | none => reject "unexpected end"
  | some x =>
    set r.next
    return x

private def indexed : Parser UInt8 := do
  let r ← get
  if h : r.pos < r.bytes.size then
    set ({bytes := r.bytes, pos := r.pos + 1} : Cursor)
    return r.bytes[r.pos]
  reject "unexpected end"

/-- Direct indexing gives the same byte, cursor and error position.
Use it in compiled code even for large modules with data segments. -/
@[csimp] private theorem byte_eq_indexed : byte = indexed := by
  funext r
  simp only [byte, indexed, bind, StateT.bind, get, getThe, MonadStateOf.get,
    StateT.get, Except.bind, pure, Except.pure, r.next_eq, r.agrees, List.head?_drop]
  by_cases h : r.pos < r.bytes.size
  · have ok : r.pos < r.bytes.data.toList.length := by simpa using h
    simp only [List.getElem?_eq_getElem ok, Array.getElem_toList, h, dite_true,
      ByteArray.getElem_eq_getElem_data]
  · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_gt h), dite_eq_right h]

def tag (b : UInt8) : Parser Unit := do
  let x ← byte
  if x != b then reject s!"expected byte {b}, found {x}"

def literal (bs : List UInt8) : Parser Unit := bs.forM tag

def slice (n : Nat) : Parser ByteArray := do
  let r ← get
  let stop := r.pos + n
  need (stop ≤ r.bytes.size) "truncated data"
  set ({bytes := r.bytes, pos := stop} : Cursor)
  return r.bytes.extract r.pos stop

/-- The boolean records the sign bit of the last septet. -/
private def leb : Parser (Nat × Nat × Bool) := do
  let mut value := 0
  let mut scale := 1
  for _ in [:5] do
    let b := (← byte).toNat
    value := value + scale * (b % 128)
    scale := scale * 128
    if b < 128 then return (value,scale,b ≥ 64)
  reject "overlong LEB32"

def unsigned : Parser Nat := do
  let (n,_,_) ← leb
  need (n < 2^32) "unsigned LEB32 overflow"
  return n

def signed : Parser Word := do
  let (n,scale,neg) ← leb
  let z := if neg then (n : Int) - scale else (n : Int)
  need (-2^31 ≤ z && z < 2^31) "signed LEB32 overflow"
  return BitVec.ofInt 32 z

private def sized (p : Parser α) : Parser α := do
  let n ← unsigned
  let stop := (← get).pos + n
  need (stop ≤ (← get).bytes.size) "truncated section"
  let x ← p
  need ((← get).pos == stop) "incorrect section or body size"
  return x

private def binary : UInt8 → Option Bin
  | 0x46 => some .eq  | 0x47 => some .ne  | 0x49 => some .lt  | 0x4b => some .gt
  | 0x4d => some .le  | 0x4f => some .ge  | 0x6a => some .add | 0x6b => some .sub
  | 0x6c => some .mul | 0x6e => some .div | 0x70 => some .rem | 0x71 => some .band
  | 0x72 => some .bor | 0x73 => some .xor | 0x74 => some .shl | 0x76 => some .shr
  | _ => none

private structure Node where
  code : Expr
  depth : Nat := 1

private structure Label where
  saved : List Node
  test : Node
  yes : Option Node := none

private def checked (x : Expr) (prev : Nat) : Parser Node := do
  need (prev < maxExprDepth) "expression depth exceeds checker limit"
  return ⟨x,prev+1⟩

private def instructions (arity count : Nat) : Parser Body := do
  let mut stack : List Node := []
  let mut labels : List Label := []
  let mut stores : Array (Body → Body) := #[]
  let mut next := arity
  for _ in [:maxCodeBytes] do
    let op ← byte
    match op with
    | 0x41 => stack := {code := .const (← signed)} :: stack
    | 0x20 =>
      let i ← unsigned
      need (i < next) "local.get outside initialized locals"
      stack := {code := .get i} :: stack
    | 0x45 =>
      let a :: s := stack | reject "eqz underflow"
      stack := (← checked (.eqz a.code) a.depth) :: s
    | 0x1b =>
      let c :: b :: a :: s := stack | reject "select underflow"
      stack := (← checked (.select a.code b.code c.code) (max c.depth (max a.depth b.depth))) :: s
    | 0x04 =>
      tag 0x7f
      let c :: s := stack | reject "missing test"
      need (labels.length < maxExprDepth) "excessive block nesting"
      labels := {saved := s, test := c} :: labels
      stack := []
    | 0x05 =>
      let [a] := stack | reject "then must produce one value"
      let ⟨s,c,none⟩ :: rest := labels | reject "unexpected else"
      labels := ⟨s,c,some a⟩ :: rest
      stack := []
    | 0x0b =>
      let [b] := stack | reject "else must produce one value"
      let ⟨s,c,some a⟩ :: rest := labels | reject "unexpected end"
      stack := (← checked (.branch c.code a.code b.code) (max c.depth (max a.depth b.depth))) :: s
      labels := rest
    | 0x21 =>
      need labels.isEmpty "local.set inside a conditional"
      need (stores.size < maxAssignments) "assignment limit"
      let i ← unsigned
      let [a] := stack | reject "store must consume the entire stack"
      if i < next then
        stores := stores.push (.update i a.code)
      else
        need (i == next && next < arity + count)
          "expected assignment to an initialized local or the next fresh local"
        stores := stores.push (.save a.code)
        next := next + 1
      stack := []
    | 0x0f =>
      need (labels.isEmpty && next == arity + count) "early return"
      let [v] := stack | reject "return must consume exactly one result"
      tag 0x0b
      return stores.foldr (fun write body => write body) (.ret v.code)
    | _ =>
      let some f := binary op | reject s!"unsupported opcode {op}"
      let b :: a :: s := stack | reject "binary underflow"
      stack := (← checked (.bin f a.code b.code) (max a.depth b.depth)) :: s
  reject "instruction limit reached"

private def signature : Parser Nat := do
  literal [1,0x60]
  let n ← unsigned
  need (n ≤ 64) "too many parameters"
  for _ in [:n] do tag 0x7f
  literal [1,0x7f]
  return n

private def memory : Parser Nat := do
  literal [1,1]
  let pages ← unsigned
  need (0 < pages && pages ≤ 65536 && (← unsigned) == pages) "expected fixed memory"
  return pages

private def exports (withData : Bool) : Parser Unit := do
  tag (if withData then 2 else 1)
  literal [3,114,117,110,0,0]
  if withData then literal [6,109,101,109,111,114,121,2,0]

private def function (arity : Nat) : Parser Body := do
  let start := (← get).pos
  let count ← match ← byte with
  | 0 => pure 0
  | 1 => do
    let n ← unsigned
    need (0 < n && arity + n ≤ maxLocals) "local limit"
    tag 0x7f
    pure n
  | _ => reject "unsupported local declarations"
  let b ← instructions arity count
  need ((← get).pos - start ≤ maxCodeBytes) "code size exceeds checker limit"
  return b

private def image : Parser ByteArray := do
  literal [1,0,0x41,0,0x0b]
  slice (← unsigned)

def module : Parser Module := do
  need ((← get).bytes.size ≤ maxModuleBytes) "module too large"
  literal [0,97,115,109,1,0,0,0]
  tag 1
  let arity ← sized signature
  tag 3
  sized (literal [1,0])
  let sec ← byte
  let mut pages := 0
  if sec == 5 then
    pages ← sized memory
    tag 7
  else need (sec == 7) "missing exports"
  sized (exports (pages > 0))
  tag 10
  let body ← sized (do tag 1; sized (function arity))
  let mut data := ByteArray.empty
  if pages > 0 then
    tag 11
    data ← sized image
  let m : Module := ⟨arity,body,data⟩
  need (m.pages == pages) "data does not match memory size"
  need ((← get).pos == (← get).bytes.size) "trailing bytes"
  return m

end Read

def decode (bytes : ByteArray) : Except String Module :=
  (Read.module.run {bytes}).map Prod.fst

def execute (bytes : ByteArray) (env : Env) (limit : Bill) : Option (Word × Nat) := do
  let m ← (decode bytes).toOption
  m.execute bytes.size env limit

/-- The cost in this theorem is determined by the binary reader. -/
theorem execute_of_decode {bytes : ByteArray} {m : Module} {limit : Bill} {env : Env}
    {w : Word} (read : decode bytes = .ok m) (h : m.body.eval env m.arity = some w)
    (fits : (m.bill bytes.size).Fits limit) :
    ∃ left, execute bytes env limit = some (w,left) ∧ limit.ops ≤ left + m.body.cost.ops := by
  rw [execute,read]
  exact Module.funded h fits

end Lorenz.Wasm
