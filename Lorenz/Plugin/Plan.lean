import Lorenz.Plugin.Traversal
import Lorenz.Plugin.Caps

/-!
# The open module's ABI

A dense plan packs the input reservations in signature order, followed by scratch.
With a common capacity, reader `r` starts at byte `4 * r * limit`.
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
Its other readers follow the wrapper's external reservations. -/
inductive Placement where
  | dense
  | routed (origin prior stride dest : Nat) (caps : List Nat)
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
  caps : List Nat := []
  /-- Maximum scratch elements before rounding the logical memory to pages. -/
  capacity : Nat := 0
  deriving DecidableEq, Repr

/-- Index of the first scan cursor, after the output length and optional mark. -/
def Plan.first (p : Plan) := p.slots + 1 + p.body.needsMark.toNat

/-- Only the memory placement changes when reusing a pass inside a wrapper. -/
def Plan.atSite (p : Plan) (place : Placement) (pages : Nat) : Plan :=
  { p with placement := place, pages }

/-- Word offsets in the fixed-size linear memory. -/
def Plan.base (p : Plan) (r : Nat) :=
  match p.placement with
  | .dense => Caps.base p.caps p.limit r
  | .routed origin prior stride _ caps =>
    if r = 0 then origin else Caps.base caps stride (prior + (r - 1))

def Plan.scratch (p : Plan) :=
  match p.placement with
  | .dense => Caps.base p.caps p.limit p.readers
  | .routed _ _ _ dest _ => dest

theorem Plan.reader_end (p : Plan) {r : Nat} (ok : r < p.readers)
    (dense : p.placement = .dense) (uniform : p.caps = []) :
    p.base r + p.limit ≤ p.scratch := by
  simpa [base,scratch,dense,uniform,Nat.succ_mul] using
    Nat.mul_le_mul_right p.limit (show r+1 ≤ p.readers from ok)

/-- Multiple inputs need a temporary for the maximum length before admission. -/
def Plan.top (p : Plan) := if p.readers ≤ 1 then 0 else p.first + p.body.temps

def Plan.locals (p : Plan) :=
  p.first + p.body.temps + (if p.readers ≤ 1 then 0 else 1)

/-- Each function computes the local maximum for its own reader list.
Only the entry point also tests the external capacities. -/
def Plan.longestOps (p : Plan) :=
  if p.readers ≤ 1 then 0 else 2 + 6 * (p.readers-1)

/-- Each individual limit contributes a read, a literal, a comparison
and an OR with the previous failure flag. All lengths are tested even
when a prior one fails. -/
def Plan.overhead (p : Plan) :=
  p.longestOps + 4 * p.caps.length

def Plan.inputStack (p : Plan) : Nat := if p.caps = [] then 2 else 3

theorem Plan.inputStack_ge (p : Plan) : 2 ≤ p.inputStack := by
  unfold inputStack
  split <;> decide

def Plan.lengths (p : Plan) (w : Wasm.Env) :=
  (List.range p.readers).map fun i => (w (lenSlot i)).toNat

def Plan.gateEnv (p : Plan) (w : Wasm.Env) :=
  if p.readers ≤ 1 then w else Wasm.store w p.top (BitVec.ofNat 32 (span (p.lengths w)))

abbrev Plan.accepts (p : Plan) (w : Wasm.Env) : Prop :=
  ((p.gateEnv w) p.top).toNat ≤ p.limit ∧ Caps.allows p.caps (p.lengths w) = true

def Plan.exportName (p : Plan) := if p.readers ≤ 1 then "run" else s!"run{p.readers}"

end Lorenz.Plugin
