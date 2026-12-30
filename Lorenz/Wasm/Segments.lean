import Lorenz.Wasm.PrefixWrapper

/-!
# Decode instruction sequences between effects and control transfers

A segment ends just before its recorded boundary. The prefix machine
executes only the ordinary instructions in the segment. A return exits
the function. A fall-through exposes the locals and operands at the
boundary, leaving the boundary itself for a separate semantics.
-/
namespace Lorenz.Wasm.Prefix
open Read

inductive Boundary where
  | call (index : Nat)
  | load (alignment offset : Nat)
  | store (alignment offset : Nat)
  | block | loop
  | jumpIf (depth : Nat)
  | jump (depth : Nat)
  | close
  deriving DecidableEq, Repr

structure Segment where
  code : List Op
  boundary : Boundary
  deriving DecidableEq, Repr

private def segment (locals : Nat) : Parser Segment := do
  let mut code := []
  for _ in [:maxCodeBytes] do
    let before ← get
    let op ← byte
    match op with
    | 0x10 => return ⟨code.reverse,.call (← unsigned)⟩
    | 0x28 | 0x36 =>
      let align ← unsigned
      need (align ≤ 2) "invalid alignment"
      let offset ← unsigned
      let b := if op = 0x28 then Boundary.load align offset else Boundary.store align offset
      return ⟨code.reverse,b⟩
    | 0x02 | 0x03 =>
      tag 0x40
      return ⟨code.reverse,if op = 2 then .block else .loop⟩
    | 0x0b => return ⟨code.reverse,.close⟩
    | 0x0c => return ⟨code.reverse,.jump (← unsigned)⟩
    | 0x0d => return ⟨code.reverse,.jumpIf (← unsigned)⟩
    | _ =>
      set before
      let [i] ← instructions 1 locals | reject "expected one instruction"
      code := i :: code
  reject "segment too large"

private def successive (selected : Selected) (n : Nat) : Parser (List Segment) := do
  let mut acc := []
  for _ in [:n] do
    need ((← get).pos < selected.stop) "segment outside the wrapper"
    acc := (← segment selected.wrapper.entry.locals) :: acc
    need ((← get).pos ≤ selected.stop) "segment crosses the wrapper boundary"
  return acc.reverse

/-- Start at the first instruction following admission in the exported
wrapper. Both positions come from the validated module and body sizes. -/
def segments (bytes : ByteArray) (name : String) (count n : Nat) : Option (List Segment) := do
  let selected ← (selectEntry bytes name count).toOption
  let (xs,_) ← ((successive selected n).run {bytes,pos := selected.pos}).toOption
  return xs

def runAt (blocks : Option (List Segment)) (i : Nat) (w : Env) (s : Stack) : Trace := do
  let b ← blocks
  let segment ← b[i]?
  run segment.code w s

end Lorenz.Wasm.Prefix
