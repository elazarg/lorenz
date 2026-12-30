import Lorenz.Plugin.Traversal

/-!
# The open module's ABI

Reader `r` starts at byte `4 * r * limit`. Scratch follows the last reader.
Local 0 is the number of initialized input words. Locals 1 through 4
are step, cell, frame and call allowances. Further input lengths
precede the word parameters. Local `slots` holds the output length. Passes with checkpoints
use the next local for the mark. Active traversals keep their own cursors and temporary heads.
-/
namespace Lorenz.Plugin

/-- A traversal keeps its temporaries through its body. A checked index frees
its temporary before entering either arm, so both arms can reuse it. -/
def Code.temps : Code → Nat
  | .skip | .stop | .set .. | .emit .. | .finish .. => 0
  | .seq a b | .branch _ a b => max a.temps b.temps
  | .update .. => 1
  | .probe _ _ _ y n => max 1 (max y.temps n.temps)
  | .loop t b => t.temps + b.temps

/-- A producer leaves space for the external readers of its consumer.
The consumer reads the intermediate in slot zero and the remaining
external readers in order. Its input limit may exceed their stride. -/
inductive Placement where
  | dense
  | front (extra : Nat)
  | back (prior stride : Nat)
  deriving DecidableEq, Repr

structure Plan where
  readers : Nat
  arity : Nat
  slots : Nat
  result : Nat
  limit : Nat
  pages : Nat
  steps : Wasm.Expr
  cells : Wasm.Expr
  body : Code
  placement : Placement := .dense
  deriving DecidableEq, Repr

/-- Index of the first scan cursor, after the output length and optional mark. -/
def Plan.first (p : Plan) := p.slots + 1 + p.body.needsMark.toNat

/-- Only the memory placement changes when reusing a pass inside a wrapper. -/
def Plan.atSite (p : Plan) (place : Placement) (pages : Nat) : Plan :=
  { p with placement := place, pages }

/-- Word offsets in the fixed-size linear memory. -/
def Plan.base (p : Plan) (r : Nat) :=
  match p.placement with
  | .dense | .front _ => r * p.limit
  | .back prior stride =>
    if r = 0 then (prior + (p.readers - 1)) * stride
    else (prior + (r - 1)) * stride

def Plan.scratch (p : Plan) :=
  match p.placement with
  | .dense => p.readers * p.limit
  | .front extra => (p.readers + extra) * p.limit
  | .back prior stride => (prior + (p.readers - 1)) * stride + p.limit

theorem Plan.reader_end (p : Plan) {r : Nat} (ok : r < p.readers) :
    p.base r + p.limit ≤ p.scratch := by
  simp only [base, scratch]
  cases p.placement with
  | dense => simpa [Nat.succ_mul] using Nat.mul_le_mul_right p.limit (show r+1 ≤ p.readers from ok)
  | front extra =>
    simpa [Nat.succ_mul] using Nat.mul_le_mul_right p.limit (show r+1 ≤ p.readers+extra by omega)
  | back prior stride =>
    simp only
    split
    · exact Nat.le_refl _
    · exact Nat.add_le_add_right (Nat.mul_le_mul_right stride (by omega)) _

/-- Multiple inputs need a temporary for the maximum length before admission. -/
def Plan.top (p : Plan) := if p.readers ≤ 1 then 0 else p.first + p.body.temps

def Plan.locals (p : Plan) :=
  p.first + p.body.temps + (if p.readers ≤ 1 then 0 else 1)

def Plan.overhead (p : Plan) := if p.readers ≤ 1 then 0 else 2 + 6 * (p.readers-1)

def Plan.lengths (p : Plan) (w : Wasm.Env) :=
  (List.range p.readers).map fun i => (w (lenSlot i)).toNat

def Plan.gateEnv (p : Plan) (w : Wasm.Env) :=
  if p.readers ≤ 1 then w else Wasm.store w p.top (BitVec.ofNat 32 (span (p.lengths w)))

def Plan.exportName (p : Plan) := if p.readers ≤ 1 then "run" else s!"run{p.readers}"

end Lorenz.Plugin
