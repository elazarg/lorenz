import Lorenz.Wasm.Prefix
import Lorenz.Wasm.Decode

/-!
# Decode the entry prefix from a direct plugin

Resolve the function export, its signature and the body's bounds.
The publication imports precede one definition. The exported function
must refer to that definition. There is no start function.

The decoder takes an instruction count at the outermost level. Both arms
of every nested instruction are decoded. No plan, compiler or gate shape
is an input. The unexamined suffix is outside this semantics. The plugin
certificate separately recognizes the whole module.
-/
namespace Lorenz.Wasm.Prefix
open Read

private structure Label where
  outer : List Op
  result : Bool
  yes : Option (List Op) := none

private def simple (tag : UInt8) (locals : Nat) : Parser Op := do
  match tag with
  | 0x41 => return .const (← signed)
  | 0x20 | 0x21 =>
    let i ← unsigned
    need (i < locals) "local index outside function"
    return if tag = 0x20 then .get i else .set i
  | 0x45 => return .eqz
  | 0x1b => return .select
  | 0x0f => return .ret
  | 0x46 => return .bin .eq
  | 0x47 => return .bin .ne
  | 0x49 => return .bin .lt
  | 0x4b => return .bin .gt
  | 0x4d => return .bin .le
  | 0x4f => return .bin .ge
  | 0x6a => return .bin .add
  | 0x6b => return .bin .sub
  | 0x6c => return .bin .mul
  | 0x6e => return .bin .div
  | 0x70 => return .bin .rem
  | 0x71 => return .bin .band
  | 0x72 => return .bin .bor
  | 0x73 => return .bin .xor
  | 0x74 => return .bin .shl
  | 0x76 => return .bin .shr
  | _ => reject "instruction outside the effect-free prefix subset"

private def instructions (count locals : Nat) : Parser (List Op) := do
  let mut labels : List Label := []
  let mut acc : List Op := []
  let mut left := count
  for _ in [:maxCodeBytes] do
    if left == 0 then return acc.reverse
    let op ← byte
    match op with
    | 0x04 =>
      let result ← byte
      need (result == 0x7f || result == 0x40) "unsupported if block type"
      need (labels.length < maxExprDepth) "prefix nested too deeply"
      labels := ⟨acc,result == 0x7f,none⟩ :: labels
      acc := []
    | 0x05 =>
      let ⟨outer,result,none⟩ :: rest := labels | reject "unexpected else"
      labels := ⟨outer,result,some acc.reverse⟩ :: rest
      acc := []
    | 0x0b =>
      let label :: rest := labels | reject "function ends before prefix"
      labels := rest
      match label.yes with
      | some yes => acc := .cond label.result yes acc.reverse :: label.outer
      | none =>
        need (!label.result) "missing value arm"
        acc := .cond false acc.reverse [] :: label.outer
    | _ => acc := (← simple op locals) :: acc
    if labels.isEmpty then left := left - 1
  if left == 0 then return acc.reverse
  reject "prefix instruction limit exceeded"

private def expect (n : Nat) : Parser Unit := do
  need ((← unsigned) == n) "unexpected index or count"

private def text (name : String) : Parser Unit := do
  let bytes := name.toUTF8
  expect bytes.size
  need ((← slice bytes.size) == bytes) "wrong name"

private def part (id : UInt8) (body : Parser α) : Parser α := do
  tag id
  let size ← unsigned
  let stop := (← get).pos + size
  need (stop ≤ (← get).bytes.size) "truncated section"
  let r ← body
  need ((← get).pos == stop) "bad section size"
  return r

structure Entry where
  imports : List String
  arity : Nat
  locals : Nat
  pages : Nat
  code : List Op
  deriving DecidableEq, Repr

private def read (name : String) (count : Nat) : Parser Entry := do
  need ((← get).bytes.size ≤ maxModuleBytes) "module too large"
  literal [0,97,115,109,1,0,0,0]
  let arity ← part 1 do
    expect 2
    tag 0x60
    expect 2
    literal [0x7f,0x7f]
    expect 1
    tag 0x7f
    tag 0x60
    let n ← unsigned
    need (n ≤ maxLocals) "too many parameters"
    for _ in [:n] do tag 0x7f
    expect 1
    tag 0x7f
    return n
  let imports ← part 2 do
    let n ← unsigned
    need (n > 0) "missing publication import"
    let mut names := []
    for _ in [:n] do
      text "lorenz"
      let size ← unsigned
      let some name := String.fromUTF8? (← slice size) | reject "bad import name"
      tag 0
      expect 0
      names := name :: names
    return names.reverse
  part 3 do
    expect 1
    expect 1
  let pages ← part 5 do
    expect 1
    tag 1
    let n ← unsigned
    need (n ≤ 65536) "oversized memory"
    expect n
    return n
  part 7 do
    expect 2
    text name
    tag 0
    expect imports.length
    text "memory"
    tag 2
    expect 0
  -- Section 10 is last and the entry is the sole definition.
  tag 10
  let len ← unsigned
  let last := (← get).bytes.size
  need ((← get).pos + len == last) "bad code section size"
  expect 1
  let size ← unsigned
  need ((← get).pos + size == last) "bad function body size"
  expect 1
  let locals := arity + (← unsigned)
  need (locals ≤ maxLocals) "too many locals"
  tag 0x7f
  let ops ← instructions count locals
  need ((← get).pos < last) "unterminated function"
  return ⟨imports,arity,locals,pages,ops⟩

def decode (bytes : ByteArray) (name : String) (count : Nat) : Except String Entry :=
  ((read name count).run {bytes}).map Prod.fst

/-- The entry's parameters occupy its first locals. All other locals
are initialized to zero, including those modified during admission. -/
def invoke (bytes : ByteArray) (name : String) (count : Nat) (params : List Word) : Trace := do
  let entry ← (decode bytes name count).toOption
  guard (params.length = entry.arity)
  run entry.code (fun i => params[i]?.getD 0) []

end Lorenz.Wasm.Prefix
