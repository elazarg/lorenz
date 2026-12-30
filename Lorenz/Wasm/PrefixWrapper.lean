import Lorenz.Wasm.PrefixDecode

/-!
# Select the exported wrapper of a multi-function module

Read the type table and the imported functions before interpreting
function indices. The last import can return two i32s. The wrapper
follows the imports and precedes one or more private helpers.

The entry's local declarations and instruction prefix are decoded
within its own body. The remaining byte interval is recorded for
independent checks of later fragments. Helper signatures and sizes
are checked here. Their bodies stay with the whole-module reader.
-/
namespace Lorenz.Wasm.Prefix
open Read

structure Signature where
  arity : Nat
  results : Nat
  deriving DecidableEq, Repr

structure Wrapper where
  entry : Entry
  lookup : Option String
  scratch : Word
  helpers : List Signature
  deriving DecidableEq, Repr

structure Selected where
  wrapper : Wrapper
  pos : Nat
  stop : Nat
  deriving DecidableEq, Repr

private def signature : Parser Signature := do
  tag 0x60
  let n ← unsigned
  need (n ≤ maxLocals) "too many parameters"
  for _ in [:n] do tag 0x7f
  let m ← unsigned
  need (m == 1 || m == 2) "unexpected result count"
  for _ in [:m] do tag 0x7f
  return ⟨n,m⟩

private def types : Parser (List Signature) := part 1 do
  let n ← unsigned
  need (n ≥ 3) "missing helper type"
  let p ← signature
  need (p.arity == 2 && p.results == 1) "invalid publication type"
  let mut acc := []
  for _ in [1:n] do acc := (← signature) :: acc
  return acc.reverse

private def imports : Parser (List String × Option String) := part 2 do
  let n ← unsigned
  need (n > 0) "missing publication import"
  let mut names := []
  let mut lookup := none
  for i in [:n] do
    text "lorenz"
    let size ← unsigned
    let some name := String.fromUTF8? (← slice size) | reject "bad import name"
    tag 0
    match ← unsigned with
    | 0 => names := name :: names
    | 1 =>
      need (0 < i && i + 1 == n) "lookup must follow publication imports"
      lookup := some name
    | _ => reject "unsupported import type"
  return (names.reverse,lookup)

private def definitions (sigs : List Signature) (lookup : Option String) :
    Parser (Nat × List Signature) := do
  let defined ← match lookup with
    | none => pure sigs
    | some _ => do
      let ⟨1,2⟩ :: rest := sigs | reject "invalid lookup signature"
      pure rest
  let ⟨arity,1⟩ :: helpers := defined | reject "invalid wrapper signature"
  need (!helpers.isEmpty) "missing private helper"
  part 3 do
    expect defined.length
    for i in [:defined.length] do expect (i + 1 + lookup.isSome.toNat)
  return (arity,helpers)

private def exports (name : String) (index : Nat) : Parser (Nat × Word) := do
  let pages ← part 5 do
    expect 1
    tag 1
    let n ← unsigned
    need (n ≤ 65536) "oversized memory"
    expect n
    return n
  let scratch ← part 6 do
    expect 1
    literal [0x7f,0,0x41]
    let address ← signed
    tag 0x0b
    return address
  part 7 do
    expect 3
    text name
    tag 0
    expect index
    text "memory"
    tag 2
    expect 0
    text "scratch"
    tag 3
    expect 0
  return (pages,scratch)

private def bound : Parser Nat := do
  let size ← unsigned
  let r ← get
  let stop := r.pos + size
  need (size > 0 && stop ≤ r.bytes.size) "invalid function body size"
  return stop

private def selectWrapper (name : String) (count : Nat) : Parser Selected := do
  need ((← get).bytes.size ≤ maxModuleBytes) "module too large"
  literal [0,97,115,109,1,0,0,0]
  let sigs ← types
  let (names,lookup) ← imports
  let (arity,helpers) ← definitions sigs lookup
  let (pages,scratch) ← exports name (names.length + lookup.isSome.toNat)
  part 10 do
    expect (helpers.length + 1)
    let stop ← bound
    expect 1
    let locals := arity + (← unsigned)
    need (locals ≤ maxLocals) "too many locals"
    tag 0x7f
    let code ← instructions count locals
    let r ← get
    need (r.pos < stop) "prefix reaches end of wrapper"
    set ({bytes := r.bytes, pos := stop} : Cursor)
    for _ in helpers do
      let last ← bound
      set ({bytes := r.bytes, pos := last} : Cursor)
    let entry := {imports := names,arity,locals,pages,code : Entry}
    return ⟨⟨entry,lookup,scratch,helpers⟩,r.pos,stop⟩

def selectEntry (bytes : ByteArray) (name : String) (count : Nat) : Except String Selected := do
  let (found,r) ← (selectWrapper name count).run {bytes}
  if r.pos != bytes.size then throw "trailing data after code section"
  return found

def decodeWrapper (bytes : ByteArray) (name : String) (count : Nat) : Option Wrapper :=
  (selectEntry bytes name count).toOption.map Selected.wrapper

def invokeWrapper (bytes : ByteArray) (name : String) (count : Nat) (params : List Word) :
    Trace := do
  let w ← decodeWrapper bytes name count
  guard (params.length = w.entry.arity)
  run w.entry.code (fun i => params[i]?.getD 0) []

end Lorenz.Wasm.Prefix
