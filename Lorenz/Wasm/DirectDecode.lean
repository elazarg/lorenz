import Lorenz.Wasm.Direct
import Lorenz.Wasm.PrefixDecode

/-!
# Read the full instruction tree of a direct word plugin

The module determines the function extent, locals, block nesting,
branch depths, memory offsets and callbacks. No source plan, gate size
or expected code is an input. Type and stack invariants for accepted
programs are separate proof obligations.
-/
namespace Lorenz.Wasm.Direct
open Read

private inductive Scope where
  | block
  | loop
  | cond (result : Bool) (yes : Option (List Op))

private structure Label where
  outer : List Op
  kind : Scope

private def branch (labels : List Label) (depth : Nat) : Parser Unit := do
  let some target := labels[depth]? | reject "branch outside the body"
  match target.kind with
  | .cond true _ => reject "branch with a value"
  | _ => return ()

private def body (locals : Nat) : Parser (List Op) := do
  let mut labels : List Label := []
  let mut code : List Op := []
  let start := (← get).pos
  for _ in [:maxCodeBytes] do
    let op ← byte
    match op with
    | 0x02 | 0x03 | 0x04 =>
      need (labels.length < maxExprDepth) "body nested too deeply"
      let shape ← byte
      need (shape == 0x40 || (op == 4 && shape == 0x7f)) "unsupported block signature"
      let kind := if op == 2 then Scope.block else if op == 3 then Scope.loop
        else Scope.cond (shape == 0x7f) none
      labels := ⟨code,kind⟩ :: labels
      code := []
    | 0x05 =>
      let ⟨outer,.cond r none⟩ :: rest := labels | reject "unexpected else"
      labels := ⟨outer,.cond r (some code.reverse)⟩ :: rest
      code := []
    | 0x0b =>
      let label :: rest := labels | do
        let cur ← get
        need (cur.pos == cur.bytes.size) "trailing bytes after function"
        need (cur.pos - start ≤ maxCodeBytes) "function too large"
        return code.reverse
      labels := rest
      let nested ← match label.kind with
        | .block => pure (Op.block code.reverse)
        | .loop => pure (.loop code.reverse)
        | .cond false none => pure (.cond false code.reverse [])
        | .cond true none => reject "missing value arm"
        | .cond r (some yes) => pure (.cond r yes code.reverse)
      code := nested :: label.outer
    | 0x0c | 0x0d =>
      let depth ← unsigned
      branch labels depth
      code := (if op == 0x0c then Op.br depth else Op.brIf depth) :: code
    | 0x10 =>
      need ((← unsigned) == 0) "expected the sole publication import"
      code := .call 0 :: code
    | 0x22 =>
      let i ← unsigned
      need (i < locals) "local index outside function"
      code := .tee i :: code
    | 0x28 | 0x36 =>
      need ((← unsigned) == 2) "expected natural i32 alignment"
      let offset ← unsigned
      code := (if op == 0x28 then Op.load offset else Op.store offset) :: code
    | _ =>
      code := liftOp (← Prefix.simple op locals) :: code
  reject "unterminated function"

structure Function where
  arity : Nat
  locals : Nat
  pages : Nat
  code : List Op
  deriving DecidableEq, Repr

private def readFunction (name : String) : Parser Function := do
  let header ← Prefix.readEntry name 0
  need (header.imports == ["publish"]) "expected one publication import"
  let code ← body header.locals
  return ⟨header.arity,header.locals,header.pages,code⟩

def decode (bytes : ByteArray) (name : String) : Except String Function :=
  ((readFunction name).run {bytes}).map Prod.fst

end Lorenz.Wasm.Direct
