import Lorenz.Plugin.Plan
import Lorenz.Wasm.Direct

/-!
# Instruction shapes for direct word statements

These lists specify what to compare against a separately decoded
function. The decoder and instruction interpreter do not consult the
statement tree, access policy or plan.

The supported fragment includes arbitrarily nested forward reads,
fixed-count loops, exits to the innermost scan and checkpoints.
-/
namespace Lorenz.Plugin.DirectBody
open Wasm Wasm.Direct

def simple : Code → Bool
  | .skip | .stop | .set .. | .emit .. | .finish .. => true
  | .seq a b | .branch _ a b => simple a && simple b
  | .loop (.each ..) b | .loop (.times ..) b => simple b
  | .update .. | .probe .. | .loop .. => false

def supported (b : Code) : Bool := simple b && !b.exits

def address (cur : Nat) : List Op := [.get cur,.const 2,.bin .shl]

def inc (cur : Nat) : List Op := [.get cur,.const 1,.bin .add,.set cur]

def load (p : Plan) (cur r i : Nat) : List Op :=
  address cur ++ [.load (4 * p.base r)] ++ [.set i]

def emit (p : Plan) (e : Expr) : List Op :=
  address p.slots ++ lift (Prefix.expr e) ++ [.store (4 * p.scratch)] ++ inc p.slots

def finish (p : Plan) (e : Expr) : List Op :=
  lift (Prefix.expr e) ++
    [.cond false [.get p.slots,.set (p.slots+1)] [.get (p.slots+1),.set p.slots]]

def guardCode (cur : Nat) (limit : Expr) : List Op :=
  lift (Prefix.expr (.bin .ge (.get cur) limit)) ++ [.brIf 1]

def scan (cur : Nat) (limit : Expr) (advance body : List Op) : List Op :=
  [.const 0,.set cur] ++
    [.block [.loop (guardCode cur limit ++ advance ++ body ++ inc cur ++ [.br 0])]]

/-- The exit index counts the enclosing conditional labels since
the nearest loop, plus the loop label itself. -/
def instructions (p : Plan) : Code → Nat → Nat → List Op
  | .skip, _, _ => []
  | .stop, _, exit => [.br exit]
  | .set i e, _, _ => lift (Prefix.expr e) ++ [.set i]
  | .emit e, _, _ => emit p e
  | .finish e, _, _ => finish p e
  | .seq a b, cur, exit => instructions p a cur exit ++ instructions p b cur exit
  | .branch e a b, cur, exit =>
    lift (Prefix.expr e) ++ [.cond false (instructions p a cur (exit+1))
      (instructions p b cur (exit+1))]
  | .loop (.each r i) b, cur, _ =>
    scan cur (.get (lenSlot r)) (load p cur r i) (instructions p b (cur+1) 1)
  | .loop (.times n) b, cur, _ =>
    scan cur (.const (BitVec.ofNat 32 n)) [] (instructions p b (cur+1) 1)
  | .update .., _, _ | .probe .., _, _ | .loop .., _, _ => []

def code (p : Plan) (b : Code) (cur : Nat) : List Op := instructions p b cur 0

end Lorenz.Plugin.DirectBody
