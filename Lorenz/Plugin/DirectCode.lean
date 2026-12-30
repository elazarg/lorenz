import Lorenz.Plugin.Plan
import Lorenz.Wasm.Direct

/-!
# Instruction shapes for direct word statements

These lists specify what to compare against a separately decoded
function. The decoder and instruction interpreter do not consult the
statement tree, access policy or plan.

Single instructions use byte offsets throughout. Logical addresses
enter the code only as multiples of four or via the i32 shift.
-/
namespace Lorenz.Plugin.DirectBody
open Wasm Wasm.Direct

/-- A zip clears its private cursor before reading the two lengths.
The logical model takes their minimum in the incoming environment. -/
def separate (cur : Nat) : Traversal → Bool
  | .zip r s .. => decide (lenSlot r ≠ cur ∧ lenSlot s ≠ cur)
  | _ => true

def safeCursors : Code → Nat → Bool
  | .seq a b, cur | .branch _ a b, cur | .probe _ _ _ a b, cur =>
    safeCursors a cur && safeCursors b cur
  | .loop t b, cur => separate cur t && safeCursors b (cur+t.temps)
  | _, _ => true

def supported (b : Code) (cur : Nat) : Bool := safeCursors b cur && !b.exits

def address (cur : Nat) : List Op := [.get cur,.const 2,.bin .shl]

def inc (cur : Nat) : List Op := [.get cur,.const 1,.bin .add,.set cur]

def loadAt (base cur i : Nat) : List Op :=
  address cur ++ [.load (4 * base)] ++ [.set i]

def load (p : Plan) (cur r i : Nat) : List Op := loadAt (p.base r) cur i

def storeAt (p : Plan) (cur : Nat) (e : Expr) : List Op :=
  address cur ++ lift (Prefix.expr e) ++ [.store (4 * p.scratch)]

def emit (p : Plan) (e : Expr) : List Op := storeAt p p.slots e ++ inc p.slots

def finish (p : Plan) (e : Expr) : List Op :=
  lift (Prefix.expr e) ++
    [.cond false [.get p.slots,.set (p.slots+1)] [.get (p.slots+1),.set p.slots]]

def probeGuard (cur reader : Nat) (e : Expr) : List Op :=
  lift (Prefix.expr e) ++ [.tee cur] ++ [.get (lenSlot reader),.bin .lt]

def pendingGuard (p : Plan) (cur : Nat) (e : Expr) : List Op :=
  lift (Prefix.expr e) ++ [.tee cur] ++ [.get (p.slots+1),.bin .ge] ++
    [.get cur,.get p.slots,.bin .lt,.bin .band]

def update (p : Plan) (cur : Nat) (e : Expr) (old : Nat) (value : Option Expr)
    (hit : Nat) : List Op :=
  let loaded := loadAt p.scratch cur old
  let written := value.elim loaded (fun v => loaded ++ storeAt p cur v)
  pendingGuard p cur e ++ [.cond false (written ++ [.const 1,.set hit]) [.const 0,.set hit]]

def minCode (dst : Nat) (x y : Expr) : List Op :=
  lift (Prefix.expr (.select x y (.bin .lt x y))) ++ [.set dst]

def start (cur : Nat) : Traversal → List Op
  | .zip r s .. => [.const 0,.set cur] ++ minCode (cur+1) (.get (lenSlot r)) (.get (lenSlot s))
  | .merge .. => [.const 0,.set cur] ++ [.const 0,.set (cur+1)]
  | .down n i => minCode cur (.const (BitVec.ofNat 32 n)) (.get i)
  | .each .. | .times .. => [.const 0,.set cur]

def finished (cur : Nat) : Traversal → Expr
  | .each r _ => .bin .ge (.get cur) (.get (lenSlot r))
  | .zip .. => .bin .ge (.get cur) (.get (cur+1))
  | .merge a b .. =>
    .bin .band (.bin .ge (.get cur) (.get (lenSlot a)))
      (.bin .ge (.get (cur+1)) (.get (lenSlot b)))
  | .times n => .bin .ge (.get cur) (.const (BitVec.ofNat 32 n))
  | .down .. => .eqz (.get cur)

def guardCode (cur : Nat) (t : Traversal) : List Op :=
  lift (Prefix.expr (finished cur t)) ++ [.brIf 1]

def available (cur reader : Nat) (yes no : List Op) : List Op :=
  [.get cur,.get (lenSlot reader),.bin .lt] ++ [.cond true yes no]

def takeHead (cur item : Nat) : List Op :=
  [.get (cur+2),.set item] ++ inc cur

def pickHead (p : Plan) (cur a b x y : Nat) (prefer : Expr) : List Op :=
  let left := load p cur a (cur+2)
  let right := load p (cur+1) b (cur+3)
  let both := right ++ lift (Prefix.expr (heads cur x y prefer))
  available cur a (left ++ available (cur+1) b both [.const 1]) (right ++ [.const 0])

def merge (p : Plan) (cur a b x y : Nat) (prefer : Expr) (item : Nat) : List Op :=
  pickHead p cur a b x y prefer ++ [.cond false (takeHead cur item) (takeHead (cur+1) item)]

def advance (p : Plan) (cur : Nat) : Traversal → List Op
  | .each r i => load p cur r i
  | .zip a b x y => load p cur a x ++ load p cur b y
  | .merge a b x y prefer item => merge p cur a b x y prefer item
  | .times _ => []
  | .down _ i => [.get cur,.const 1,.bin .sub] ++ [.tee cur] ++ [.set i]

def edge (cur : Nat) : Traversal → List Op
  | .down .. | .merge .. => [.br 0]
  | _ => inc cur ++ [.br 0]

def scan (p : Plan) (cur : Nat) (t : Traversal) (body : List Op) : List Op :=
  start cur t ++ [.block [.loop (guardCode cur t ++ advance p cur t ++ body ++ edge cur t)]]

/-- The exit index counts the enclosing conditional labels since
the nearest loop, plus the loop label itself. -/
def instructions (p : Plan) : Code → Nat → Nat → List Op
  | .skip, _, _ => []
  | .stop, _, exit => [.br exit]
  | .set i e, _, _ => lift (Prefix.expr e) ++ [.set i]
  | .emit e, _, _ => emit p e
  | .finish e, _, _ => finish p e
  | .update e old value hit, cur, _ => update p cur e old value hit
  | .seq a b, cur, exit => instructions p a cur exit ++ instructions p b cur exit
  | .branch e a b, cur, exit =>
    lift (Prefix.expr e) ++ [.cond false (instructions p a cur (exit+1))
      (instructions p b cur (exit+1))]
  | .probe r i e a b, cur, exit =>
    probeGuard cur r e ++ [.cond false (load p cur r i ++ instructions p a cur (exit+1))
      (instructions p b cur (exit+1))]
  | .loop t b, cur, _ => scan p cur t (instructions p b (cur+t.temps) 1)

def code (p : Plan) (b : Code) (cur : Nat) : List Op := instructions p b cur 0

end Lorenz.Plugin.DirectBody
