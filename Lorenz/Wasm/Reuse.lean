import Lorenz.Wasm.Function

/-!
# Recycling locals in a straight-line word implementation

A generated body introduces one fresh virtual local at each assignment.
Walk backwards from the return expression. The reads that become live
at a statement have their last use there. Both arms of a branch count.
On the forward pass its right-hand side reads the old mapping, then a
`local.set` can reuse a dying input's slot, including a parameter.

This is a proposal pass. The validator has its own interpretation of the
encoded local indices and receives no liveness information from here.
-/
namespace Lorenz.Wasm.Reuse

private structure Uses where
  live : Std.HashSet Nat := {}
  last : List Nat := []

private def Uses.note (u : Uses) (i : Nat) : Uses :=
  if u.live.contains i then u else ⟨u.live.insert i,i :: u.last⟩

private def scan (u : Uses) : Expr → Uses
  | .const _ => u
  | .get i => u.note i
  | .eqz x => scan u x
  | .bin _ x y => scan (scan u x) y
  | .select x y z | .branch x y z => scan (scan (scan u x) y) z

private structure Write where
  value : Expr
  last : List Nat
  dead : Bool

/-- The input of this pass must be in single assignment form. -/
private def collect (slot : Nat) (rev : List (Nat × Expr)) : Body →
    Option (List (Nat × Expr) × Expr)
  | .ret e => some (rev,e)
  | .save e next => collect (slot + 1) ((slot,e) :: rev) next
  | .update .. => none

private def backward (rev : List (Nat × Expr)) (out : Expr) : Std.HashSet Nat × List Write := Id.run do
  let mut live := (scan {} out).live
  let mut plan := []
  for (slot,e) in rev do
    let dead := !live.contains slot
    let reads := scan ⟨live.erase slot,[]⟩ e
    live := reads.live
    plan := ⟨e,reads.last,dead⟩ :: plan
  return (live,plan)

private def rename (slots : Array Nat) : Expr → Option Expr
  | .const w => some (.const w)
  | .get i => Expr.get <$> slots[i]?
  | .eqz x => Expr.eqz <$> rename slots x
  | .bin op x y => return .bin op (← rename slots x) (← rename slots y)
  | .select x y c => return .select (← rename slots x) (← rename slots y) (← rename slots c)
  | .branch c x y => return .branch (← rename slots c) (← rename slots x) (← rename slots y)

def allocate (arity : Nat) (body : Body) : Option Body := do
  let (rev,out) ← collect arity [] body
  guard (!rev.isEmpty)
  let (live,plan) := backward rev out
  let mut slots := Array.range arity
  let mut free := (List.range arity).filter (fun i => !live.contains i)
  let mut next := arity
  let mut writes : List (Option Nat × Expr) := []
  for w in plan do
    let rhs ← rename slots w.value
    for x in w.last do free := (← slots[x]?) :: free
    let dest := free.head?
    let slot := dest.getD next
    if dest.isSome then free := free.drop 1 else next := next + 1
    slots := slots.push slot
    writes := (dest,rhs) :: writes
    -- Keep dead writes. The validator still has to check their safety.
    if w.dead then free := slot :: free
  guard (next < slots.size)
  let result ← rename slots out
  return writes.foldl (fun tail (dest,rhs) => match dest with
    | none => .save rhs tail
    | some slot => .update slot rhs tail) (.ret result)

end Lorenz.Wasm.Reuse
