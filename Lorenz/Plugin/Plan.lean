import Lorenz.Plugin.Code

/-!
# The open module's ABI

The input starts at byte zero. Stores start at byte `4 * limit`.
Local 0 is the number of initialized input words. Locals 1 through 4
are step, cell, frame and call allowances. Further parameters are user
words. Local `slots` holds the output length. Passes with checkpoints
use the next local for the mark. Each active scan has one cursor.
-/
namespace Lorenz.Plugin

def Code.scans : Code → Nat
  | .skip | .stop | .set .. | .emit .. | .finish .. => 0
  | .seq a b | .branch _ a b => max a.scans b.scans
  | .scan _ b => b.scans + 1

structure Plan where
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

def Plan.locals (p : Plan) := p.first + p.body.scans

end Lorenz.Plugin
