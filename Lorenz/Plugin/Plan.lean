import Lorenz.Plugin.Code

/-!
# The open module's ABI

Reader `r` starts at byte `4 * r * limit`. Scratch follows the last reader.
Local 0 is the number of initialized input words. Locals 1 through 4
are step, cell, frame and call allowances. Further input lengths
precede the word parameters. Local `slots` holds the output length. Passes with checkpoints
use the next local for the mark. Each active scan has one cursor.
-/
namespace Lorenz.Plugin

/-- A scan keeps its cursor through its body. A checked index frees
its temporary before entering either arm, so both arms can reuse it. -/
def Code.temps : Code → Nat
  | .skip | .stop | .set .. | .emit .. | .finish .. => 0
  | .seq a b | .branch _ a b => max a.temps b.temps
  | .probe _ _ _ y n => max 1 (max y.temps n.temps)
  | .scan _ _ b => b.temps + 1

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
  deriving DecidableEq, Repr

/-- Index of the first scan cursor, after the output length and optional mark. -/
def Plan.first (p : Plan) := p.slots + 1 + p.body.needsMark.toNat

/-- Word offsets in the fixed-size linear memory. -/
def Plan.base (p : Plan) (r : Nat) := r * p.limit
def Plan.scratch (p : Plan) := p.readers * p.limit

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
