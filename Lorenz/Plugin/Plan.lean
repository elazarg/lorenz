import Lorenz.Plugin.Traversal

/-!
# The open module's ABI

In a dense plan reader `r` starts at byte `4 * r * limit`, followed by scratch.
A pipeline can place the intermediate and scratch in either order.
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

/-- A dense plan places the output after all reader slots. A routed
pass has independent offsets for its first reader and its destination.
Its other readers follow the fixed external stride. -/
inductive Placement where
  | dense
  | routed (origin prior stride dest : Nat)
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
  | .dense => r * p.limit
  | .routed origin prior stride _ =>
    if r = 0 then origin else (prior + (r - 1)) * stride

def Plan.scratch (p : Plan) :=
  match p.placement with
  | .dense => p.readers * p.limit
  | .routed _ _ _ dest => dest

theorem Plan.reader_end (p : Plan) {r : Nat} (ok : r < p.readers)
    (dense : p.placement = .dense) : p.base r + p.limit ≤ p.scratch := by
  simpa [base,scratch,dense,Nat.succ_mul] using
    Nat.mul_le_mul_right p.limit (show r+1 ≤ p.readers from ok)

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
