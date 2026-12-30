import Lorenz.Wasm.Ceiling.Code
import Lorenz.Wasm.PrefixDecode

/-!
# Read an ordinary Wasm `run` export

Assume a validated module. Only function imports are accepted. Resolve
the export through the import, function and type sections, and read the
corresponding body in full. Other definitions cannot be called by it.

The flat machine has no unwinding operation. Require an empty stack at
each void label, and at each branch after consuming its condition.
-/
namespace Lorenz.Wasm.Ceiling
open Read

private structure Signature where
  arity : Nat
  firstI32 : Bool
  result : Option UInt8

private def integer : Parser UInt8 := do
  let t ← byte
  need (t == 0x7f || t == 0x7e) "expected i32 or i64"
  return t

private def signature : Parser Signature := do
  tag 0x60
  let n ← unsigned
  need (n ≤ maxLocals) "too many parameters"
  let mut first := false
  for i in [:n] do
    let t ← integer
    if i == 0 then first := t == 0x7f
  let results ← unsigned
  need (results ≤ 1) "multiple results"
  let result ← if results == 1 then some <$> integer else pure none
  return ⟨n,first,result⟩

private def vector (p : Parser α) : Parser (List α) := do
  let mut xs := []
  for _ in [:(← unsigned)] do xs := (← p) :: xs
  return xs.reverse

private def typeRef (types : List Signature) : Parser Signature := do
  let some s := types[← unsigned]? | reject "bad function type index"
  return s

private def imported (types : List Signature) : Parser Signature := do
  discard <| slice (← unsigned)
  discard <| slice (← unsigned)
  tag 0
  typeRef types

private def exported : Parser Nat := do
  let mut run := none
  for _ in [:(← unsigned)] do
    let name ← slice (← unsigned)
    let kind ← byte
    let i ← unsigned
    if name == ⟨⟨[114,117,110]⟩⟩ then
      need (kind == 0 && run.isNone) "expected a unique run function"
      run := some i
  let some i := run | reject "missing run export"
  return i

private def skipI64 : Parser Unit := do
  for i in [:10] do
    let b ← byte
    if b < 128 then
      need (i < 9 || b == 0 || b == 127) "signed LEB64 overflow"
      return
  reject "overlong LEB64"

/-- Before resolution, branch operands are depths in the label stack. -/
private def instruction (imports : List Signature) (locals : Nat) (b : UInt8) : Parser Op := do
  match b with
  | 0x02 | 0x03 =>
    tag 0x40
    return if b == 2 then .block else .loop
  | 0x0c => return .br (← unsigned)
  | 0x0d => return .brIf (← unsigned)
  | 0x10 =>
    let some s := imports[← unsigned]? | reject "call to a non-import"
    return .opaqueOp s.arity s.result.isSome
  | 0x1a => return .opaqueOp 1 false
  | 0x22 =>
    let i ← unsigned
    need (i < locals) "local index outside function"
    return .tee i
  | 0x23 | 0x24 =>
    discard unsigned
    return if b == 0x23 then .opaqueOp 0 true else .opaqueOp 1 false
  | 0x42 =>
    skipI64
    return .opaqueOp 0 true
  | 0x50 | 0x79 | 0x7a | 0x7b | 0xa7 | 0xac | 0xad | 0xc2 | 0xc3 | 0xc4 =>
    return .opaqueOp 1 true
  | _ =>
    if (0x51 ≤ b && b ≤ 0x5a) || (0x7c ≤ b && b ≤ 0x8a) then
      return .opaqueOp 2 true
    if b == 0x28 || b == 0x29 || (0x2c ≤ b && b ≤ 0x37) || (0x3a ≤ b && b ≤ 0x3e) then
      -- Plain memarg only. In particular no extra memory index.
      need ((← unsigned) ≤ 3) "unsupported memory flags"
      discard unsigned
      return if b < 0x36 then .opaqueOp 1 true else .opaqueOp 2 false
    match ← Prefix.simple b locals with
    | .const v => return .const v
    | .get i => return .get i
    | .set i => return .set i
    | .eqz => return .eqz
    | .bin f => return .bin f
    | .select => return .select
    | .ret => return .ret
    | .cond .. => reject "unsupported conditional"

private def nextHeight (height : Nat) (op : Op) : Parser Nat := do
  let (pops,push) := match op with
    | .const _ | .get _ => (0,true)
    | .set _ | .brIf _ | .ret => (1,false)
    | .tee _ | .eqz => (1,true)
    | .bin _ => (2,true)
    | .select => (3,true)
    | .block | .loop | .br _ => (0,false)
    | .opaqueOp n r => (n,r)
  need (pops ≤ height) "operand stack underflow"
  let h := height - pops + push.toNat
  match op with
  | .block | .loop | .br _ | .brIf _ => need (h == 0) "nonempty stack at label or branch"
  | .ret => return 0
  | _ => pure ()
  return h

private inductive Token where
  | instr (op : Op)
  | close (target : Nat)

/-- Read backwards. A label's destination is known at its closing
delimiter, so all enclosed branches can now use absolute indices. -/
private def resolve (rev : List Token) : Parser (List Op) := do
  let mut labels : List Nat := []
  let mut code := []
  for t in rev do
    match t with
    | .close pc => labels := pc :: labels
    | .instr op =>
      match op with
      | .br d | .brIf d =>
        let some target := labels[d]? | reject "branch outside explicit labels"
        code := (match op with | .br _ => Op.br target | _ => .brIf target) :: code
      | .block | .loop =>
        labels := labels.tail
        code := op :: code
      | _ => code := op :: code
  return code

private def instructions (imports : List Signature) (locals stop : Nat) : Parser (List Op) := do
  let mut rev : List Token := []
  let mut labels : List (Option Nat) := []
  let mut height := 0
  let mut pc := 0
  for _ in [:maxCodeBytes] do
    let b ← byte
    if b == 0x0b then
      let start :: rest := labels | do
        need ((← get).pos == stop) "wrong function end"
        return ← resolve rev
      need (height == 0) "nonempty stack at end of void label"
      rev := .close (start.getD pc) :: rev
      labels := rest
    else
      let op ← instruction imports locals b
      height ← nextHeight height op
      if b == 2 || b == 3 then
        need (labels.length < maxExprDepth) "excessive nesting"
        labels := (if b == 3 then some (pc+1) else none) :: labels
      rev := .instr op :: rev
      pc := pc + 1
  reject "unterminated function"

private def bodies (imports defs : List Signature) (index : Nat) : Parser Entry := do
  need (imports.length ≤ index) "run must be defined"
  let j := index - imports.length
  let some s := defs[j]? | reject "bad run index"
  need (s.firstI32 && s.result == some 0x7f) "expected run(i32, ...) -> i32"
  let count ← unsigned
  need (count == defs.length) "wrong number of bodies"
  let mut result := none
  for i in [:count] do
    let size ← unsigned
    if i == j then
      need (size ≤ maxCodeBytes) "function too large"
      let stop := (← get).pos + size
      let mut locals := s.arity
      for _ in [:(← unsigned)] do
        locals := locals + (← unsigned)
        need (locals ≤ maxLocals) "too many locals"
        discard integer
      let code ← instructions imports locals stop
      result := some (Entry.mk s.arity locals code)
    else discard <| slice size
  let some entry := result | reject "missing run body"
  return entry

private def readModule : Parser Entry := do
  let size := (← get).bytes.size
  need (size ≤ maxModuleBytes) "module too large"
  literal [0,97,115,109,1,0,0,0]
  let mut last := 0
  let mut types := []
  let mut imports := []
  let mut defs := []
  let mut index := none
  let mut result := none
  for _ in [:size] do
    if (← get).pos == size then
      let some e := result | reject "missing code section"
      return e
    let id ← byte
    if id != 0 then
      need (last < id) "duplicate or out-of-order section"
      last := id
    let n ← unsigned
    let stop := (← get).pos + n
    need (stop ≤ size) "truncated section"
    match id with
    | 0 | 4 | 5 | 6 | 9 | 11 => discard <| slice n
    | 1 => types ← vector signature
    | 2 => imports ← vector (imported types)
    | 3 => defs ← vector (typeRef types)
    | 7 => index := some (← exported)
    | 10 =>
      let some i := index | reject "missing run export"
      result := some (← bodies imports defs i)
    | _ => reject "unsupported section"
    need ((← get).pos == stop) "bad section size"
  reject "unterminated module"

def decode (bytes : ByteArray) : Except String Entry :=
  (readModule.run {bytes}).map Prod.fst

end Lorenz.Wasm.Ceiling
